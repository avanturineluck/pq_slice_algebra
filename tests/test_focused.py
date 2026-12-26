"""Focused checks for the shrincs.py bridge, sparse reconstruction, column openings and the gate.

Run from the repository root:

    python3 -W error -m unittest discover -s tests -p "test_*.py" -v
"""

from __future__ import annotations

import contextlib
from dataclasses import replace
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Tuple
import unittest
from unittest import mock

import sympy as sp

import pq_slice_algebra as psa

GATE_PATH = Path(__file__).resolve().parent.parent / "scripts" / "gate.py"


def _load_gate() -> Any:
    spec = importlib.util.spec_from_file_location("pq_slice_algebra_gate", GATE_PATH)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {GATE_PATH}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


gate = _load_gate()


# --- shrincs.py bridge ------------------------------------------------------------------------


class _StubErr:
    """Error type of the stub module; the stub never returns one."""


class _StubAddress:
    def __init__(self, first: int, second: int) -> None:
        self.fields = (first, second)

    def serialize(self) -> bytes:
        return bytes(22)


class _StubShrincs:
    """Interface-only stand-in: it has the constants and lengths of the bridge laws, and no security."""

    WOTS_C_CONSTANT_SUM = 240
    SHRINCS_SF_SIGNATURE_SIZE_MIN = 548
    SHRINCS_SF_SIGNATURE_SIZE_MAX = 4615
    SHRINCS_SL_SIGNATURE_SIZE = 5777
    FXMSS_SHAPE_UNBALANCED = 1
    Err = _StubErr
    WotsCPk = _StubAddress
    WotsCGrind = _StubAddress

    @staticmethod
    def shrincs_keygen(seed: bytes, shape: bytes) -> Tuple[bytes, bytes]:
        return seed + shape, bytes(48)

    @staticmethod
    def shrincs_sign(msg: bytes, ctx: bytes, sk: bytes, index: int, randomizer: Optional[bytes]) -> bytes:
        return hashlib.sha256(ctx + b"|" + msg).digest().ljust(548 if index == 0 else 564, b"\0")

    @staticmethod
    def shrincs_verify(msg: bytes, sig: bytes, ctx: bytes, pk: bytes) -> bool:
        return sig[:32] == hashlib.sha256(ctx + b"|" + msg).digest()


def _raising(exc: Exception) -> Callable[[str], Any]:
    def importer(name: str) -> Any:
        raise exc

    return importer


class BridgeStatusTest(unittest.TestCase):
    """Every bridge outcome is reported once in the form the gate parses, and a broken module raises."""

    def _run(self, env: Mapping[str, str], importer: Callable[[str], Any]) -> str:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = psa._run_optional_shrincs_bridge(22, 10, env=env, importer=importer)
        self.assertEqual(out.getvalue().count("SHRINCS_BRIDGE_STATUS="), 1)
        self.assertEqual(gate.parse_bridge_status(out.getvalue()), status)
        return status

    def test_standalone_does_not_import(self) -> None:
        importer = _raising(AssertionError("shrincs must not be imported"))
        self.assertEqual(self._run({"PYTHON_NO_SHRINCS_IMPORT": "1"}, importer), "standalone")

    def test_missing_module_is_absent(self) -> None:
        missing = ModuleNotFoundError("No module named 'shrincs'", name="shrincs")
        self.assertEqual(self._run({}, _raising(missing)), "absent")

    def test_broken_module_raises(self) -> None:
        for exc in (
            ModuleNotFoundError("No module named 'missing_internal_dep'", name="missing_internal_dep"),
            ImportError("cannot import name 'x' from 'shrincs'", name="shrincs"),
            RuntimeError("init boom"),
        ):
            with self.subTest(exc=exc), contextlib.redirect_stdout(io.StringIO()):
                with self.assertRaises(type(exc)) as caught:
                    psa._run_optional_shrincs_bridge(22, 10, env={}, importer=_raising(exc))
                self.assertIs(caught.exception, exc)

    def test_live_module_is_exercised_and_adds_two_laws(self) -> None:
        laws_before = psa._CHECKS_PASSED
        self.addCleanup(setattr, psa, "_CHECKS_PASSED", laws_before)
        self.assertEqual(self._run({}, lambda name: _StubShrincs), "exercised")
        self.assertEqual(psa._CHECKS_PASSED - laws_before, 2)


# --- sparse reconstruction --------------------------------------------------------------------


class MixedHeightSliceTest(unittest.TestCase):
    """climb_slice restores omitted empty siblings and rejects them when they are supplied."""

    def test_empty_sibling_is_omitted_not_supplied(self) -> None:
        pk_seed = sp.Symbol("pk_seed")

        def merge(lvl: int, idx: int, left: psa.TreeNode, right: psa.TreeNode) -> psa.TreeNode:
            return psa.monoid_merge(psa.DENSE_BIP363_SPEC, lvl, idx, left, right, pk_seed)

        def empty() -> psa.TreeNode:
            return psa.empty_node(psa.DENSE_BIP363_SPEC)

        def climb(
            opened: Dict[Tuple[int, int], psa.TreeNode], frontier: Dict[Tuple[int, int], psa.TreeNode]
        ) -> Tuple[bool, Optional[psa.TreeNode]]:
            ok, root, _spine, _frontier, _recon = psa.climb_slice(
                2,
                sorted(opened, key=lambda c: psa.leaf_interval(c[0], c[1])),
                opened,
                frontier,
                empty_factory=empty,
                is_empty_fn=lambda node: node.is_empty,
                merge_fn=merge,
            )
            return ok, root

        # Terminals: active (0, 0), empty (0, 1) and an active height-1 terminal (1, 1).
        low = psa.active_node(sp.Symbol("L00"), ())
        high = psa.active_node(sp.Symbol("L11"), ())
        parent = merge(1, 0, low, empty())
        root = merge(2, 0, parent, high)

        self.assertEqual(climb({(0, 0): low}, {(1, 1): high}), (True, root))
        self.assertEqual(climb({(1, 1): high}, {(1, 0): parent}), (True, root))
        self.assertEqual(climb({(0, 0): low, (1, 1): high}, {}), (True, root))
        self.assertEqual(climb({(0, 0): low}, {(0, 1): empty(), (1, 1): high}), (False, None))


# --- column multiproofs -----------------------------------------------------------------------


class ColumnMultiproofTest(unittest.TestCase):
    """An opening binds to the caller's root, reads queries as a set and rejects altered parts."""

    def test_root_binding_query_set_and_tampering(self) -> None:
        geom, pk_seed = psa.SYM_GEOM, sp.Symbol("pk_seed")
        values = [sp.Integer(1000 + j) for j in range(geom.n_cols)]
        tree = psa.build_column_tree(geom, pk_seed, sp.Symbol("col_tag"), 0, values)
        proof = psa.open_column_multiproof(tree, [1, 5, 19])

        def verify(mp: psa.ColumnMultiproof, cols: Sequence[int], root: Optional[sp.Expr]) -> bool:
            return psa.verify_column_multiproof(geom, pk_seed, mp, cols, expected_root=root)

        self.assertTrue(verify(proof, [1, 5, 19], tree.root))
        self.assertTrue(verify(proof, [19, 1, 5, 1], tree.root))
        self.assertTrue(psa.verify_column_multiproof(geom, pk_seed, proof, [1, 5, 19]))

        # A self-consistent opening of another tree passes alone and fails against the expected root.
        other = psa.build_column_tree(geom, pk_seed, sp.Symbol("col_tag"), 0, values[::-1])
        other_proof = psa.open_column_multiproof(other, [1, 5, 19])
        self.assertTrue(verify(other_proof, [1, 5, 19], None))
        self.assertFalse(verify(other_proof, [1, 5, 19], tree.root))

        bad_leaf = replace(proof, opened_cols={**proof.opened_cols, 5: sp.Integer(0)})
        self.assertFalse(verify(bad_leaf, [1, 5, 19], tree.root))
        coord = min(proof.frontier_hashes)
        bad_frontier = replace(proof, frontier_hashes={**proof.frontier_hashes, coord: psa.ZERO_16})
        self.assertFalse(verify(bad_frontier, [1, 5, 19], tree.root))


# --- gate accounting --------------------------------------------------------------------------

CPU_STAT = "usage_usec {}\nuser_usec 60\nsystem_usec 40\nnr_periods 0\nnr_throttled 0\nthrottled_usec 0\n"
PRESSURE_SOME = "some avg10=0.50 avg60=0.25 avg300=0.10 total=700\n"
PRESSURE_FULL = "full avg10=0.00 avg60=0.00 avg300=0.00 total=300\n"

# Child program that rewrites one fixture file: argv is the path and the new content.
REWRITE = "import pathlib, sys; pathlib.Path(sys.argv[1]).write_text(sys.argv[2], encoding='utf-8')"


class GateAccountingTest(unittest.TestCase):
    """Records, deltas and exit codes over synthetic cgroup directories and short commands."""

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.cgroup = self.root / "cgroup"
        self.cgroup.mkdir()
        self._write("cpu.stat", CPU_STAT.format(100))

    def _write(self, name: str, text: str) -> None:
        (self.cgroup / name).write_text(text, encoding="utf-8")

    def _battery(self, name: str, code: str, *args: str, accepted: Optional[Tuple[str, ...]] = None) -> Any:
        return gate.Battery(name, [sys.executable, "-c", code, *args], {}, accepted)

    def _gate(self, batteries: List[Any], *flags: str, live: bool = False) -> Tuple[int, List[Dict[str, Any]]]:
        """Run the gate and return its exit code and JSON records."""
        argv = ["--log-dir", str(self.root / "logs"), *flags]
        if not live:
            argv += ["--cgroup-dir", str(self.cgroup)]
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            code = gate.main(argv, batteries=batteries)
        return code, [json.loads(line) for line in out.getvalue().splitlines()]

    def test_resolve_cgroup_v2_mountinfo_cases(self) -> None:
        mount = self.root / "mounted subtree"
        leaf = mount / "leaf"
        leaf.mkdir(parents=True)
        (mount / "escape").symlink_to(self.root, target_is_directory=True)
        escaped = str(mount).replace(" ", r"\040")
        mountinfo = f"31 20 0:27 /ns/sub {escaped} rw - cgroup2 cgroup rw\n"
        read_text = Path.read_text

        def read_fixture(path: Path, *args: Any, **kwargs: Any) -> str:
            if path == Path("/proc/self/mountinfo"):
                return mountinfo
            return read_text(path, *args, **kwargs)

        with mock.patch.object(gate, "live_cgroup_path") as live, mock.patch.object(Path, "read_text", read_fixture):
            live.return_value = "/ns/sub/leaf"
            self.assertEqual(gate.resolve_cgroup_v2().directory, leaf.resolve())
            live.return_value = "/ns/sub/escape"
            escaped_location = gate.resolve_cgroup_v2()
            self.assertIsNone(escaped_location.directory)
            self.assertIn("escapes its mount", escaped_location.error or "")

    def test_unspawnable_battery_keeps_maxrss_none(self) -> None:
        code, records = self._gate([gate.Battery("missing", ["/nonexistent-pq-slice-executable"], {})])
        self.assertEqual(code, 1)
        self.assertEqual([record["step"] for record in records], ["missing", "whole_gate"])
        for record in records:
            self.assertIsNone(record["maxrss_kib"])

    def test_default_batteries_prefers_sibling_mypy_and_checks_tests_dir(self) -> None:
        bin_dir = self.root / "bin"
        bin_dir.mkdir()
        python = bin_dir / "python3"
        python.symlink_to(sys.executable)
        mypy = bin_dir / "mypy"
        mypy.touch()
        mypy.chmod(0o755)
        with mock.patch.object(gate.shutil, "which", return_value="other-mypy"):
            (battery,) = gate.default_batteries(["types"], str(python), None, self.root)
        self.assertEqual(battery.argv[0], str(mypy))
        self.assertNotIn("--ignore-missing-imports", battery.argv)
        self.assertEqual(battery.argv[-4:], ["pq_slice_algebra.py", "tests", "scripts/gate.py", "scripts/build_pages.py"])

    def test_summary_line_includes_bridge_and_discontinuities(self) -> None:
        program = REWRITE + "; print('SHRINCS_BRIDGE_STATUS=absent')"
        battery = self._battery(
            "default", program, str(self.cgroup / "cpu.stat"), CPU_STAT.format(90), accepted=("absent",)
        )
        code, records = self._gate([battery])
        self.assertEqual(code, 0)
        child, whole = records
        self.assertIn("bridge=absent", gate.summary_line(child))
        self.assertNotIn("bridge=", gate.summary_line(whole))
        for record in records:
            self.assertEqual(record["measurement_status"], "complete")
            self.assertIn("measurement=complete discontinuities=1", gate.summary_line(record))

    def test_passing_command_emits_battery_and_gate_records(self) -> None:
        for name in ("cpu.pressure", "memory.pressure", "io.pressure"):
            self._write(name, PRESSURE_SOME + PRESSURE_FULL)
        report = self.root / "report.jsonl"
        code, records = self._gate([self._battery("pass", "print('child text')")], "--report", str(report))
        self.assertEqual(code, 0)
        self.assertEqual([record["record_type"] for record in records], ["battery", "gate"])
        for record in records:
            self.assertGreater(record["wall_ns"], 0)
            self.assertEqual(record["measurement_status"], "complete")
            self.assertEqual(record["scope"]["attribution"], "shared")
            self.assertEqual(record["cgroup"]["cpu.pressure"]["some"]["delta_total_us"], 0)
        written = [json.loads(line) for line in report.read_text(encoding="utf-8").splitlines()]
        self.assertEqual(written, records)
        self.assertEqual(len((self.root / "logs" / "gate.log").read_text(encoding="utf-8").splitlines()), 2)

    def test_failing_command_fails_the_gate(self) -> None:
        code, records = self._gate([self._battery("fail", "raise SystemExit(3)")])
        self.assertEqual((code, records[0]["exit_code"], records[-1]["exit_code"]), (1, 3, 1))

    def test_only_cpu_stat_is_mandatory(self) -> None:
        self._write("cpu.pressure", PRESSURE_SOME)
        code, records = self._gate([self._battery("sparse", "pass")])
        figures = records[0]["cgroup"]
        self.assertEqual((code, records[0]["measurement_status"]), (0, "complete"))
        self.assertIsNone(figures["cpu.pressure"]["full"])
        self.assertIsNone(figures["io.pressure"]["some"])
        self.assertEqual(figures["memory.peak_bytes"], {"start": None, "end": None, "delta": None})
        self.assertEqual(figures["unavailable"]["end"]["memory.current"], "unavailable")

        (self.cgroup / "cpu.stat").unlink()
        code, records = self._gate([self._battery("unmeasured", "pass")])
        self.assertEqual((code, records[-1]["measurement_status"]), (2, "incomplete"))

    def test_negative_memory_current_delta_is_recorded(self) -> None:
        self._write("memory.current", "1000\n")
        shrink = self._battery("shrink", REWRITE, str(self.cgroup / "memory.current"), "400\n")
        code, records = self._gate([shrink])
        self.assertEqual(code, 0)
        self.assertEqual(records[0]["cgroup"]["memory.current_bytes"], {"start": 1000, "end": 400, "delta": -600})
        self.assertEqual(records[0]["discontinuities"], [])

    def test_batteries_have_independent_deltas(self) -> None:
        cpu_stat = str(self.cgroup / "cpu.stat")
        code, records = self._gate(
            [
                self._battery("first", REWRITE, cpu_stat, CPU_STAT.format(1100)),
                self._battery("second", REWRITE, cpu_stat, CPU_STAT.format(1350)),
            ]
        )
        self.assertEqual(code, 0)
        self.assertEqual([record["step"] for record in records], ["first", "second", "whole_gate"])
        usage = [record["cgroup"]["cpu.stat"]["delta"]["usage_usec"] for record in records]
        self.assertEqual(usage, [1000, 250, 1250])
        self.assertGreaterEqual(records[2]["wall_ns"], records[0]["wall_ns"] + records[1]["wall_ns"])

    def test_bridge_status_decides_the_default_battery(self) -> None:
        accepted = ("exercised", "absent")
        absent = "import sys; sys.stdout.buffer.write('  \\u2022 SHRINCS_BRIDGE_STATUS=absent\\n'.encode())"
        self.assertEqual(self._gate([self._battery("default", absent, accepted=accepted)])[0], 0)
        self.assertEqual(self._gate([self._battery("default", "pass", accepted=accepted)])[0], 1)
        required = self._gate([self._battery("default", absent, accepted=accepted)], "--require-shrincs")
        self.assertEqual(required[0], 1)
        with self.assertRaises(SystemExit) as caught:
            self._gate([self._battery("other", "pass")], "--require-shrincs")
        self.assertEqual(caught.exception.code, 2)

    def test_unresolved_cgroup_runs_no_battery(self) -> None:
        unresolved = gate.CgroupLocation(None, None, None, "no cgroup2 mount")
        with mock.patch.object(gate, "resolve_cgroup_v2", return_value=unresolved):
            code, records = self._gate([self._battery("skipped", "pass")], live=True)
        self.assertEqual(code, 2)
        self.assertEqual([record["record_type"] for record in records], ["gate"])
        self.assertEqual(records[0]["measurement_status"], "incomplete")

    def test_optimized_interpreter_is_refused(self) -> None:
        completed = subprocess.run([sys.executable, "-O", str(GATE_PATH)], capture_output=True, check=False)
        self.assertEqual((completed.returncode, completed.stdout), (2, b""))


if __name__ == "__main__":
    unittest.main()
