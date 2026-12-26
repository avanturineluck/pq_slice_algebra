# Contributing

Corrections to the mathematics, clearer derivations and better checks are all welcome. Keep `pq_slice_algebra.py` a single importable file whose narrative can be read from top to bottom.

## Checks

Run the gate from the repository root before proposing a change, and include its `whole_gate` line with the proposal:

```sh
python3 scripts/gate.py
```

| Battery | Command | Claim |
| --- | --- | --- |
| `default` | `python3 -W error pq_slice_algebra.py` | All laws and the three global auditors pass without warnings, and the live bridge is `exercised` or `absent` |
| `standalone` | `PYTHON_NO_SHRINCS_IMPORT=1 python3 -W error pq_slice_algebra.py` | The same holds without importing `shrincs.py` |
| `focused` | `python3 -W error -m unittest discover -s tests -p "test_*.py" -v` | The focused claims below hold |
| `types` | `mypy --ignore-missing-imports pq_slice_algebra.py tests scripts/gate.py scripts/build_pages.py` | The reference, all Python modules under `tests/`, the gate and the Pages compiler type-check |

Use `--battery <name>` to run one battery through the gate. The gate runs the source tree and does not build or install a distribution, so a change to `pyproject.toml` also needs `python3 -m pip install .` in a fresh environment.

Build the living concept paper with the Python standard library. The output directory contains `index.html` and an empty `.nojekyll` file.

```sh
python3 -W error scripts/build_pages.py --input-md docs/vision-and-concept-paper.md --out-dir _site
```

### Focused tests

One test class runs with `python3 -W error -m unittest discover -s tests -p "test_*.py" -k <class> -v`.

| Class | Claim |
| --- | --- |
| `BridgeStatusTest` | Each bridge outcome is reported once in the form the gate parses, a broken `shrincs.py` raises instead of being reported as absent, and a live bridge adds two laws |
| `MixedHeightSliceTest` | `climb_slice` reconstructs the reference root across terminals of different heights when empty siblings are omitted, and rejects an empty node that is supplied |
| `ColumnMultiproofTest` | A column opening binds to the caller's `expected_root`, reads queries as a set, and rejects an altered leaf or frontier hash |
| `GateAccountingTest` | The gate discovers the cgroup v2 mount, reports separate battery and whole-gate deltas, separates battery failures from measurement failures, and treats only `cpu.stat` as mandatory |
| `ShrincsConcordanceTest` | All 29 Act I frame lengths and compression counts, BIP-340 tag digests, exact N_240 chain count, UXMSS(2)/BXMSS(1) paths, and S = 5777 verification ceilings match docs/shrincs-concordance.md |
| `CommitRecursionConcordanceTest` | Frontier extremes, D = 3 column opening coordinates, external root and wire-order checks, SheafSliceMonoid cap_depth bounds, shifted-coset power-sum identities, and parameterized wire breakdowns match docs/commit-recursion-concordance.md |
| `HermiteIntegerConcordanceTest` | Signed w × 64-bit little-endian two's-complement round-trips, buffer and fixed-space tables, center_lift_mod uniqueness and aliasing limits, and Act IX 4 × 16-bit limb-carry vectors match docs/hermite-integer-concordance.md |
| `PagesBuildTest` | The compiler produces deterministic standalone HTML with native MathML, checks navigation and links, rejects unsafe input and builds the living paper |

Add a focused test when a change introduces behavior that no existing law or test would notice breaking. Prefer extending a law beside the code it describes; use `tests/` for behavior that a normal run cannot reach.

### Reading the measurements

- On a cgroup shared with other processes, `scope=shared`, the cgroup deltas include their load. Compare `cpu_user_s` and `cpu_sys_s`, which count only the gate's own processes, and use `stall_ratio` to see how much of the wall time was spent waiting.
- Pass `--dedicated-cgroup` only when the gate was launched inside a fresh cgroup of its own. The gate records that declaration and cannot verify it.
- A figure the kernel does not expose is reported as unavailable and never as zero. A negative `memory.current` delta is an ordinary result.

## Evidence conventions

- Say which kind of evidence a number has: an algebraic count, a verified law, a parameterized size, a worst-case count, a serialized length, a measured run or a formal proof. The README describes what each one supports.
- Name the supplied parameters of a parameterized size, and call it exact only when it is the length of a defined serialization.
- State whether a count is worst-case or parameterized. Call it an average only when the distribution is stated and the average is derived or measured.
- Give a law a label that claims no more than its condition evaluates.
- Record the environment and the revision beside a measured result, and write times in UTC ending in `Z`.

## Encoding conventions

- Give every encoded integer an explicit width, signedness and byte order, for example "unsigned 32-bit, big-endian nonce" or "unsigned 64-bit value as four 16-bit limbs, least significant first".
- Give every hash input a fixed field order, and either a fixed total length or an encoded length for each variable field.
- Separate normalizing a set from validating a sequence. An interface that sorts and deduplicates its input says so, and a wire object is rejected when it is not already in canonical order.
- Keep the domain-separation strings that begin with `v15_`, the `p2c_v15_inv_*` invoice salts, and the string `ExpandA_v15`. They are inputs to the symbolic transcripts, and changing one changes every value derived from it.
- Use single-column characters in symbol names. The glyph auditor rejects combining and double-width characters.

## Labels and invariants

A design statement that others need to cite gets a label of the form `kind:area:slug`, for example `inv:<area>:<slug>` for an invariant. Write the label beside the full statement, and cite the label instead of restating the text.

An invariant is a property that every later change must preserve, so it is argued and ratified before any code, test or review relies on it as one. A proposal states the property, its reason, its scope and its cost.

No invariant has been ratified. The following are open proposals, listed so that they can be discussed, and a change need not satisfy them:

- `inv:framing:unambiguous-interpretation`: an accepted encoding has exactly one meaning, and decoding then encoding returns the same bytes.
- `inv:fiber:semantic-merge`: a successful merge represents the declared combination of its children's values.
- `inv:slice:explicit-presence`: an absent node is distinguishable from every active node, including one with a zero value.
- `inv:slice:canonical-cut`: a selection determines one spine and one frontier, and has one canonical left-to-right order.
- `inv:slice:reconstruction-agreement`: a valid opening reproduces the source tree's value at every spine coordinate, including the root.
- `inv:verification:statement-binding`: a composed verifier identifies the public inputs, commitments and parameters on which its decision rests.

## Design trade-offs

- **Auditors use `assert`.** The three global auditors and some preconditions in the reference are `assert` statements, which `python3 -O` removes. Explicit exceptions would hold in every mode, but they touch many sites across the file. That conversion is backlog work. Until then the gate refuses to run optimized and clears `PYTHONOPTIMIZE` for its children.
- **mypy ignores all missing imports.** Overrides limited to `sympy` and `shrincs` would still catch a misspelled import elsewhere. The global setting matches the documented command, and the narrower overrides are backlog work.
- **`expected_root` is optional.** `verify_column_multiproof` otherwise checks an opening only against the root that the proof itself claims. A mandatory argument would rule out forgetting the comparison, but would break existing four-argument callers. New callers pass `expected_root` unless they compare `code_root` themselves.

## License of contributions

Contributions are accepted under [MIT No Attribution (`MIT-0`)](LICENSE), the license of this repository. By proposing a change you confirm that you may license it on those terms.
