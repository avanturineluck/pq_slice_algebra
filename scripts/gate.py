#!/usr/bin/env python3
"""Serialized verification gate with wall-clock, process and Linux cgroup v2 accounting.

Batteries run one after another. Each battery, and the gate as a whole, is reported with its start
sample, end sample and deltas beside its wall time and its own CPU time:

  * stdout (and --report):  one compact JSON object per line, "battery" records then one "gate" record;
  * stderr and gate.log:    the same figures as one readable line per record;
  * <log-dir>/<step>.*.log: the output of each child command, kept apart from the records.

Exit codes: 0 all batteries passed and every mandatory measurement is complete; 1 a battery failed
(this takes precedence); 2 a usage, preflight or measurement failure.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Mapping, NamedTuple, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BATTERY_NAMES = ("default", "standalone", "focused", "types")
FAILURE_TAIL_LINES = 80

CPU_STAT_REQUIRED = ("usage_usec", "user_usec", "system_usec")
CPU_STAT_KEYS = CPU_STAT_REQUIRED + ("nr_periods", "nr_throttled", "throttled_usec")
PRESSURE_FILES = ("cpu.pressure", "memory.pressure", "io.pressure")
PRESSURE_AVERAGES = ("avg10", "avg60", "avg300")

_OCTAL_ESCAPE = re.compile(r"\\([0-7]{3})")
_BRIDGE_STATUS = re.compile(r"^\s*(?:•\s*)?SHRINCS_BRIDGE_STATUS=([a-z_]+)\s*$", re.MULTILINE)


class Battery(NamedTuple):
    """One child command. accepted_bridge is None when the command reports no bridge status."""

    name: str
    argv: Sequence[str]
    env_overrides: Mapping[str, Optional[str]]
    accepted_bridge: Optional[Tuple[str, ...]] = None


class CgroupLocation(NamedTuple):
    """The sampled cgroup directory. overridden marks a directory supplied by the caller."""

    mount: Optional[str]
    path: Optional[str]
    directory: Optional[Path]
    error: Optional[str] = None
    overridden: bool = False


class CgroupDelta(NamedTuple):
    """Start, end and delta figures. discontinuities lists monotone counters that went backwards."""

    report: Dict[str, Any]
    discontinuities: List[str]
    complete: bool


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


# --- cgroup v2 discovery and sampling ---------------------------------------------------------


def live_cgroup_path() -> Optional[str]:
    """Return this process's cgroup v2 path as the kernel reports it, or None if unreadable."""
    try:
        text = Path("/proc/self/cgroup").read_text(encoding="utf-8", errors="surrogateescape")
    except OSError:
        return None
    for line in text.splitlines():
        if line.startswith("0::"):
            return line[3:]
    return None


def _unescape_mountinfo(field: str) -> str:
    return _OCTAL_ESCAPE.sub(lambda match: chr(int(match.group(1), 8)), field)


def resolve_cgroup_v2() -> CgroupLocation:
    """Map this process's cgroup v2 path onto a mounted directory.

    The mount root is stripped from the cgroup path because a container or cgroup namespace may
    mount only a subtree. The result must stay below the mount point after symlink resolution.
    """
    cg_path = live_cgroup_path()
    if cg_path is None:
        return CgroupLocation(None, None, None, "no readable cgroup v2 (0::) entry in /proc/self/cgroup")
    try:
        mountinfo = Path("/proc/self/mountinfo").read_text(encoding="utf-8", errors="surrogateescape")
    except OSError as exc:
        return CgroupLocation(None, cg_path, None, f"cannot read /proc/self/mountinfo: {exc}")

    best: Optional[Tuple[str, str]] = None
    for line in mountinfo.splitlines():
        # Optional fields vary in number, so the filesystem type is located after the " - " separator.
        left, separator, right = line.partition(" - ")
        mount_fields, fs_fields = left.split(), right.split()
        if not separator or len(mount_fields) < 5 or not fs_fields or fs_fields[0] != "cgroup2":
            continue
        root, mount = _unescape_mountinfo(mount_fields[3]), _unescape_mountinfo(mount_fields[4])
        if root == "/" or cg_path == root or cg_path.startswith(root.rstrip("/") + "/"):
            if best is None or len(root) > len(best[0]):
                best = (root, mount)
    if best is None:
        return CgroupLocation(None, cg_path, None, "no matching cgroup2 mount in /proc/self/mountinfo")

    root, mount = best
    relative = cg_path if root == "/" else cg_path[len(root) :]
    mount_real = os.path.realpath(mount)
    directory = os.path.realpath(os.path.join(mount_real, relative.lstrip("/")))
    if os.path.commonpath([mount_real, directory]) != mount_real:
        return CgroupLocation(mount_real, cg_path, None, f"cgroup path escapes its mount: {directory}")
    if not os.path.isdir(directory):
        return CgroupLocation(mount_real, cg_path, None, f"cgroup directory is not accessible: {directory}")
    return CgroupLocation(mount_real, cg_path, Path(directory))


def _parse_cpu_stat(text: str) -> Dict[str, int]:
    counters = {key: int(value) for key, value in (line.split() for line in text.splitlines() if line.strip())}
    missing = [key for key in CPU_STAT_REQUIRED if key not in counters]
    if missing:
        raise ValueError(f"missing {', '.join(missing)}")
    return counters


def _parse_pressure(text: str) -> Dict[str, Dict[str, float]]:
    stalls: Dict[str, Dict[str, float]] = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        kind, *tokens = line.split()
        entry: Dict[str, float] = {}
        for token in tokens:
            key, _, value = token.partition("=")
            entry[key] = int(value) if key == "total" else float(value)
        stalls[kind] = entry
    return stalls


def _parse_bytes(text: str) -> Optional[int]:
    value = text.strip()
    return None if value == "max" else int(value)


def _count_lines(text: str) -> int:
    return sum(1 for line in text.splitlines() if line.strip())


_CGROUP_FILES: Dict[str, Callable[[str], Any]] = {
    "cpu.stat": _parse_cpu_stat,
    "cpu.pressure": _parse_pressure,
    "memory.pressure": _parse_pressure,
    "io.pressure": _parse_pressure,
    "memory.current": _parse_bytes,
    "memory.peak": _parse_bytes,
    "cgroup.procs": _count_lines,
}


def _read_figure(path: Path, parser: Callable[[str], Any]) -> Tuple[Any, Optional[str]]:
    try:
        value = parser(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return None, "unavailable"
    except (OSError, ValueError) as exc:
        return None, f"error: {exc}"
    return value, "unavailable" if value is None else None


def sample_cgroup(cg_dir: Optional[Path]) -> Dict[str, Any]:
    """Sample every accounting file once, keyed by its kernel name.

    A figure the kernel does not expose is None with its reason under "unavailable"; it is never
    replaced by zero, which would read as a measurement.
    """
    sample: Dict[str, Any] = {"cgroup_path": live_cgroup_path(), "unavailable": {}}
    for file_name, parser in _CGROUP_FILES.items():
        value: Any = None
        reason: Optional[str] = "unavailable"
        if cg_dir is not None:
            value, reason = _read_figure(cg_dir / file_name, parser)
        sample[file_name] = value
        if reason is not None:
            sample["unavailable"][file_name] = reason
    try:
        sample["loadavg"] = Path("/proc/loadavg").read_text(encoding="utf-8").strip()
    except OSError:
        sample["loadavg"] = None
    return sample


def diff_cgroup(start: Mapping[str, Any], end: Mapping[str, Any], wall_ns: int) -> CgroupDelta:
    """Pair two samples with their deltas; stall_ratio is the PSI stall total over the wall time.

    Only cpu.stat is mandatory. memory.current is a gauge, so a negative delta is an ordinary result.
    """
    discontinuities: List[str] = []

    def counter_delta(label: str, before: Optional[float], after: Optional[float]) -> Optional[int]:
        if before is None or after is None:
            return None
        delta = int(after) - int(before)
        if delta < 0:
            discontinuities.append(f"{label}: {delta}")
        return delta

    cpu_start, cpu_end = start["cpu.stat"], end["cpu.stat"]
    report: Dict[str, Any] = {
        "cpu.stat": {
            "start": cpu_start,
            "end": cpu_end,
            "delta": {
                key: counter_delta(f"cpu.stat.{key}", (cpu_start or {}).get(key), (cpu_end or {}).get(key))
                for key in CPU_STAT_KEYS
            },
        }
    }
    for file_name in PRESSURE_FILES:
        report[file_name] = {}
        for kind in ("some", "full"):
            before = (start[file_name] or {}).get(kind)
            after = (end[file_name] or {}).get(kind)
            if before is None and after is None:
                report[file_name][kind] = None
                continue
            total = counter_delta(
                f"{file_name}.{kind}.total", (before or {}).get("total"), (after or {}).get("total")
            )
            ratio = round(total / (wall_ns / 1000.0), 6) if total is not None and wall_ns > 0 else None
            report[file_name][kind] = {"start": before, "end": after, "delta_total_us": total, "stall_ratio": ratio}

    current_start, current_end = start["memory.current"], end["memory.current"]
    report["memory.current_bytes"] = {
        "start": current_start,
        "end": current_end,
        "delta": None if current_start is None or current_end is None else current_end - current_start,
    }
    report["memory.peak_bytes"] = {
        "start": start["memory.peak"],
        "end": end["memory.peak"],
        "delta": counter_delta("memory.peak", start["memory.peak"], end["memory.peak"]),
    }
    report["loadavg"] = {"start": start["loadavg"], "end": end["loadavg"]}
    report["unavailable"] = {"start": start["unavailable"], "end": end["unavailable"]}
    return CgroupDelta(report, discontinuities, cpu_start is not None and cpu_end is not None)


def _measurement(
    start: Mapping[str, Any], end: Mapping[str, Any], wall_ns: int, location: CgroupLocation, dedicated: bool
) -> Dict[str, Any]:
    """Return the scope, cgroup and completeness fields shared by battery and gate records."""
    delta = diff_cgroup(start, end, wall_ns)
    # Both cpu.stat samples and a stable scope suffice for the required deltas.
    # Counter discontinuities and optional file errors remain diagnostics in the JSON report.
    scope_changed = not location.overridden and any(
        sample["cgroup_path"] != location.path for sample in (start, end)
    )
    return {
        "scope": {
            # An inherited cgroup also carries other processes, so its deltas describe their load as
            # well. Only a scope created for this run makes them the gate's own.
            "attribution": "gate-owned" if dedicated else "shared",
            "uid": os.getuid(),
            "euid": os.geteuid(),
            "nice": os.nice(0),
            "cgroup_mount": location.mount,
            "cgroup_path": location.path,
            "cgroup_dir": None if location.directory is None else str(location.directory),
            "cgroup_dir_overridden": location.overridden,
            "cgroup_procs_start": start["cgroup.procs"],
            "cgroup_procs_end": end["cgroup.procs"],
            "scope_changed": scope_changed,
        },
        "cgroup": delta.report,
        "discontinuities": delta.discontinuities,
        "measurement_status": "complete" if delta.complete and not scope_changed else "incomplete",
    }


# --- battery execution ------------------------------------------------------------------------


def parse_bridge_status(text: str) -> str:
    """Return the last SHRINCS_BRIDGE_STATUS value printed by the reference, or "unmarked"."""
    statuses = _BRIDGE_STATUS.findall(text)
    return str(statuses[-1]) if statuses else "unmarked"


def _read_log(path: Path) -> str:
    return path.read_text(encoding="utf-8", errors="replace")


def run_battery(
    battery: Battery, *, workdir: Path, log_dir: Path, location: CgroupLocation, dedicated: bool = False
) -> Dict[str, Any]:
    """Run one child command to completion and return its record."""
    stdout_log = log_dir / f"{battery.name}.stdout.log"
    stderr_log = log_dir / f"{battery.name}.stderr.log"

    # Optimized bytecode would strip the reference's assert-based auditors from the child.
    env_overrides: Dict[str, Optional[str]] = {"PYTHONOPTIMIZE": None, "PYTHONDONTWRITEBYTECODE": "1"}
    env_overrides.update(battery.env_overrides)
    env = {key: value for key, value in os.environ.items() if key not in env_overrides}
    env.update({key: value for key, value in env_overrides.items() if value is not None})

    failures: List[str] = []
    user_s = system_s = 0.0
    maxrss_kib: Optional[int] = None
    with open(stdout_log, "wb") as out, open(stderr_log, "wb") as err:
        started_utc = utc_now()
        start = sample_cgroup(location.directory)
        t0 = time.monotonic_ns()
        try:
            process = subprocess.Popen(
                list(battery.argv), cwd=workdir, env=env, stdin=subprocess.DEVNULL, stdout=out, stderr=err
            )
        except OSError as exc:
            exit_code = 127
            failures.append(f"cannot start: {exc}")
        else:
            try:
                # wait4 returns this child's own usage. RUSAGE_CHILDREN would accumulate every earlier
                # child and report a peak RSS shared by all of them.
                _, status, usage = os.wait4(process.pid, 0)
            except BaseException:
                process.kill()
                process.wait()
                raise
            exit_code = os.waitstatus_to_exitcode(status)
            process.returncode = exit_code  # Reaped here, so Popen must not report it as still running.
            user_s, system_s, maxrss_kib = usage.ru_utime, usage.ru_stime, usage.ru_maxrss
            if exit_code != 0:
                failures.append(f"exit code {exit_code}")
        wall_ns = time.monotonic_ns() - t0
        end = sample_cgroup(location.directory)
        ended_utc = utc_now()

    bridge_status = "n/a"
    if battery.accepted_bridge is not None:
        bridge_status = parse_bridge_status(_read_log(stdout_log))
        if bridge_status not in battery.accepted_bridge:
            failures.append(f"bridge status {bridge_status}, expected {' or '.join(battery.accepted_bridge)}")

    return {
        "record_type": "battery",
        "step": battery.name,
        "argv": list(battery.argv),
        "env_overrides": env_overrides,
        "started_utc": started_utc,
        "ended_utc": ended_utc,
        "exit_code": exit_code,
        "signal": -exit_code if exit_code < 0 else None,
        "failures": failures,
        "bridge_status": bridge_status,
        "wall_ns": wall_ns,
        "wall_s": round(wall_ns / 1e9, 6),
        "process_cpu_us": {"user": round(user_s * 1e6), "system": round(system_s * 1e6)},
        "maxrss_kib": maxrss_kib,
        **_measurement(start, end, wall_ns, location, dedicated),
        "log_paths": {"stdout": str(stdout_log), "stderr": str(stderr_log)},
    }


# --- reporting --------------------------------------------------------------------------------


def _span(figures: Mapping[str, Any]) -> str:
    start, end, delta = figures["start"], figures["end"], figures["delta"]
    if start is None and end is None:
        return "unavailable"
    return f"{start}->{end}({'unknown' if delta is None else format(delta, '+d')})"


def _pressure_summary(name: str, stall: Optional[Mapping[str, Any]]) -> str:
    if stall is None:
        return f"{name}=unavailable"
    start, end = stall["start"] or {}, stall["end"] or {}
    averages = "->".join("/".join(str(side.get(key)) for key in PRESSURE_AVERAGES) for side in (start, end))
    total = _span({"start": start.get("total"), "end": end.get("total"), "delta": stall["delta_total_us"]})
    return f"{name}.avg10/60/300={averages} {name}.total_us={total} {name}.stall_ratio={stall['stall_ratio']}"


def summary_line(record: Mapping[str, Any]) -> str:
    """Render one record as a single line holding the same samples and deltas as its JSON form."""
    scope, cgroup, cpu = record["scope"], record["cgroup"], record["process_cpu_us"]
    cpu_stat = cgroup["cpu.stat"]
    parts = [
        f"[{record['step']}]",
        f"exit={record['exit_code']}",
        f"failures={'; '.join(record['failures']) or 'none'}",
    ]
    if record.get("bridge_status") not in (None, "n/a"):
        parts.append(f"bridge={record['bridge_status']}")
    parts.extend(
        [
            f"start={record['started_utc']}",
            f"end={record['ended_utc']}",
            f"wall_s={record['wall_s']:.3f}",
            f"cpu_user_s={cpu['user'] / 1e6:.3f}",
            f"cpu_sys_s={cpu['system'] / 1e6:.3f}",
            f"maxrss_kib={record['maxrss_kib']}",
            f"scope={scope['attribution']}",
            f"cgroup={scope['cgroup_path'] or scope['cgroup_dir']}",
            f"measurement={record['measurement_status']}",
        ]
    )
    if record.get("discontinuities"):
        parts.append(f"discontinuities={len(record['discontinuities'])}")
    for key in CPU_STAT_KEYS:
        sides = {side: (cpu_stat[side] or {}).get(key) for side in ("start", "end", "delta")}
        parts.append(f"cpu.stat.{key}={_span(sides)}")
    for file_name in PRESSURE_FILES:
        for kind in ("some", "full"):
            parts.append(_pressure_summary(f"{file_name}.{kind}", cgroup[file_name][kind]))
    parts.append(f"memory.current_bytes={_span(cgroup['memory.current_bytes'])}")
    parts.append(f"memory.peak_bytes={_span(cgroup['memory.peak_bytes'])}")
    return " ".join(parts)


def _append_line(path: Path, line: str) -> None:
    with open(path, "a", encoding="utf-8", errors="backslashreplace") as handle:
        handle.write(line + "\n")


def _emit(record: Mapping[str, Any], log_dir: Path, report: Optional[Path]) -> None:
    line = json.dumps(record, separators=(",", ":"))
    print(line, flush=True)
    if report is not None:
        _append_line(report, line)
    summary = summary_line(record)
    print(summary, file=sys.stderr, flush=True)
    _append_line(log_dir / "gate.log", summary)


def _print_failure_tail(record: Mapping[str, Any]) -> None:
    for stream, path in record["log_paths"].items():
        tail = _read_log(Path(path)).splitlines()[-FAILURE_TAIL_LINES:]
        print(f"--- {record['step']} {stream}: last {len(tail)} lines of {path}", file=sys.stderr)
        for line in tail:
            print(line, file=sys.stderr)


# --- gate -------------------------------------------------------------------------------------


def _executable(value: str) -> str:
    """Anchor a relative path to the caller's directory, since children run in the repository root."""
    return os.path.abspath(value) if os.sep in value else value


def default_batteries(names: Sequence[str], python: str, mypy: Optional[str], log_dir: Path) -> List[Battery]:
    if mypy is None and os.sep in python:
        # A virtual environment can symlink its interpreter while keeping its own mypy.
        candidate = Path(os.path.abspath(python)).parent / "mypy"
        if candidate.is_file() and os.access(candidate, os.X_OK):
            mypy = str(candidate)
    if mypy is None:
        mypy = shutil.which("mypy")
    mypy_argv = [python, "-m", "mypy"] if mypy is None else [mypy]
    reference = [python, "-W", "error", "pq_slice_algebra.py"]
    batteries = [
        Battery("default", reference, {"PYTHON_NO_SHRINCS_IMPORT": None}, ("exercised", "absent")),
        Battery("standalone", reference, {"PYTHON_NO_SHRINCS_IMPORT": "1"}, ("standalone",)),
        Battery(
            "focused",
            [python, "-W", "error", "-m", "unittest", "discover", "-s", "tests", "-p", "test_*.py", "-v"],
            {},
        ),
        Battery(
            "types",
            [
                *mypy_argv,
                "--cache-dir",
                str(log_dir / "mypy_cache"),
                "--ignore-missing-imports",
                "pq_slice_algebra.py",
                "tests",
                "scripts/gate.py",
                "scripts/build_pages.py",
            ],
            {},
        ),
    ]
    return [battery for battery in batteries if battery.name in names]


def run_gate(
    batteries: Sequence[Battery], *, log_dir: Path, report: Optional[Path], location: CgroupLocation, dedicated: bool
) -> int:
    """Run the batteries in order, emit every record and return the gate's exit code."""
    self_start = resource.getrusage(resource.RUSAGE_SELF)
    started_utc = utc_now()
    start = sample_cgroup(location.directory)
    t0 = time.monotonic_ns()

    records: List[Dict[str, Any]] = []
    measurable = start["cpu.stat"] is not None
    if measurable:
        for battery in batteries:
            record = run_battery(
                battery, workdir=REPO_ROOT, log_dir=log_dir, location=location, dedicated=dedicated
            )
            records.append(record)
            _emit(record, log_dir, report)
            if record["failures"]:
                _print_failure_tail(record)
    else:
        reason = location.error or f"cpu.stat {start['unavailable']['cpu.stat']}"
        print(f"gate: no battery was run because the cgroup cannot be measured: {reason}", file=sys.stderr)

    wall_ns = time.monotonic_ns() - t0
    end = sample_cgroup(location.directory)
    ended_utc = utc_now()
    self_end = resource.getrusage(resource.RUSAGE_SELF)

    measurement = _measurement(start, end, wall_ns, location, dedicated)
    if any(record["measurement_status"] != "complete" for record in records):
        measurement["measurement_status"] = "incomplete"
    failures = [record["step"] for record in records if record["failures"]]
    if failures:
        exit_code = 1
    else:
        exit_code = 0 if measurement["measurement_status"] == "complete" else 2

    cpu = {
        "self_user": round((self_end.ru_utime - self_start.ru_utime) * 1e6),
        "self_system": round((self_end.ru_stime - self_start.ru_stime) * 1e6),
        "children_user": sum(record["process_cpu_us"]["user"] for record in records),
        "children_system": sum(record["process_cpu_us"]["system"] for record in records),
    }
    peaks = (record["maxrss_kib"] for record in records if record["maxrss_kib"] is not None)
    gate_record: Dict[str, Any] = {
        "record_type": "gate",
        "step": "whole_gate",
        "batteries": {record["step"]: "failed" if record["failures"] else "passed" for record in records},
        "started_utc": started_utc,
        "ended_utc": ended_utc,
        "exit_code": exit_code,
        "failures": failures,
        "wall_ns": wall_ns,
        "wall_s": round(wall_ns / 1e9, 6),
        "process_cpu_us": {
            "user": cpu["self_user"] + cpu["children_user"],
            "system": cpu["self_system"] + cpu["children_system"],
            **cpu,
        },
        "maxrss_kib": max(peaks, default=None),
        **measurement,
        "cgroup_error": location.error,
        "log_dir": str(log_dir),
    }
    _emit(gate_record, log_dir, report)
    return exit_code


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Run the serialized verification batteries on Linux cgroup v2.")
    parser.add_argument("--log-dir", help="directory for child logs and gate.log (default: a new temporary directory)")
    parser.add_argument("--report", help="also write the JSON lines to this file")
    parser.add_argument("--require-shrincs", action="store_true", help="fail unless the live bridge is exercised")
    parser.add_argument(
        "--dedicated-cgroup",
        action="store_true",
        help="declare that this run was launched inside a fresh cgroup holding only the gate",
    )
    parser.add_argument("--cgroup-dir", help="sample this directory instead of the discovered cgroup")
    parser.add_argument(
        "--battery", action="append", choices=BATTERY_NAMES, help="run only this battery (repeatable; default: all)"
    )
    parser.add_argument("--python", default=sys.executable, help="interpreter for the child commands")
    parser.add_argument(
        "--mypy", help="mypy executable (default: beside --python, then PATH, then the interpreter's module)"
    )
    return parser


def main(argv: Optional[Sequence[str]] = None, *, batteries: Optional[Sequence[Battery]] = None) -> int:
    """Run the gate. batteries replaces the built-in commands so tests can use short ones."""
    if sys.flags.optimize != 0:
        print("gate: refusing to run under -O or PYTHONOPTIMIZE, which strips assert", file=sys.stderr)
        return 2
    parser = _build_parser()
    args = parser.parse_args(argv)
    names: Sequence[str] = args.battery or BATTERY_NAMES
    if batteries is not None:
        names = [battery.name for battery in batteries]
    if args.require_shrincs and "default" not in names:
        parser.error("--require-shrincs needs the default battery")

    try:
        log_dir = Path(args.log_dir or tempfile.mkdtemp(prefix="pq-slice-algebra-gate-")).resolve()
        log_dir.mkdir(parents=True, exist_ok=True)
        report = Path(args.report).resolve() if args.report else None
        for path in (log_dir / "gate.log", report):
            if path is not None:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("", encoding="utf-8")
        print(f"gate: logs in {log_dir}", file=sys.stderr)

        if batteries is None:
            python = _executable(args.python)
            mypy = None if args.mypy is None else _executable(args.mypy)
            batteries = default_batteries(names, python, mypy, log_dir)
        if args.require_shrincs:
            batteries = [
                battery._replace(accepted_bridge=("exercised",)) if battery.name == "default" else battery
                for battery in batteries
            ]
        if args.cgroup_dir is None:
            location = resolve_cgroup_v2()
        else:
            location = CgroupLocation(None, None, Path(args.cgroup_dir).resolve(), overridden=True)
        return run_gate(
            batteries, log_dir=log_dir, report=report, location=location, dedicated=args.dedicated_cgroup
        )
    except OSError as exc:
        print(f"gate: cannot record the run: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
