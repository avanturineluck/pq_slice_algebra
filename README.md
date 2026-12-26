# pq_slice_algebra

Read the [living concept paper](https://avanturineluck.github.io/pq_slice_algebra/) ([Markdown source](docs/vision-and-concept-paper.md)).

`pq_slice_algebra` is an executable symbolic reference for post-quantum authenticated slice algebra. One Python file models selected SHRINCS (BIP-363) constructions, sparse authenticated trees that carry typed weights, and coset-sumcheck proofs with column multiproofs, and it checks the stated laws each time it runs.

The file is organized as Act 0, a reusable library, followed by Acts I–XIII, which exercise that library and print the laws they verify. Hash functions are uninterpreted symbols unless a section says otherwise, so a law describes structure and arithmetic rather than the strength of a hash.

## Where to start

| If you are interested in | Read | What it covers |
| --- | --- | --- |
| Overview | [living concept paper](https://avanturineluck.github.io/pq_slice_algebra/) ([Markdown source](docs/vision-and-concept-paper.md)) | How the reference connects to the design questions and formal proofs |
| SHRINCS and BIP-363 | Acts I, IV–VI | Byte-derived SHA-256 framing, WOTS+C and WOTS-TW chains, FXMSS tree shapes, and the composite scheme with its `2^40`-signature hypertree |
| Authenticated sparse trees | Act 0 §0.2, Acts II–III | The `FiberMonoid` interface, sparse merges, `climb_slice` reconstruction, and the spine, frontier and hidden-node partition |
| Coset-sumcheck and multiproofs | Act 0 §§0.3–0.4, Acts IX–X | Field towers, coset geometry, column trees and multiproofs, limb-carry range proofs, capability sheaves and R1CS gates |
| Formal proofs | [Lean guide](lean/README.md) | 36 public Lean 4 theorems cover dyadic intervals, frontier partition and counting, authentication paths and singleton equivalence, sparse reconstruction, SHA-256 framing, wire projection, checked fixed-width channel sums, signed 64-bit limb encoding and centered modular lifting |

Acts VII, VIII and XI–XIII apply the same algebra to quorum vaults, pay-to-contract, threshold Module-LWE and verifiable encryption. They are independent extensions and are not needed to follow the rows above.

## Install and reproduce

Python 3.10 or later and SymPy are required; mypy is needed only for the type check. The following pins the versions of the tested baseline.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install "sympy==1.14.0" "mypy==2.5.0"
```

Run every check from the repository root with one command:

```sh
python3 scripts/gate.py
```

The gate runs four batteries in sequence. Each can also be run directly.

| Battery | Command | What it shows |
| --- | --- | --- |
| `default` | `python3 -W error pq_slice_algebra.py` | Every law holds without warnings, with the live `shrincs.py` bridge when that module is importable |
| `standalone` | `PYTHON_NO_SHRINCS_IMPORT=1 python3 -W error pq_slice_algebra.py` | Every law holds with the bridge switched off |
| `focused` | `python3 -W error -m unittest discover -s tests -p "test_*.py" -v` | Bridge states, sparse reconstruction, column openings and gate accounting behave as documented |
| `types` | `mypy pq_slice_algebra.py tests scripts/gate.py scripts/build_pages.py` | The reference, its tests, the gate and the Pages compiler type-check |

The gate needs Linux with cgroup v2. It writes one JSON object per line to standard output, one for each battery and one for the whole gate, with start samples, end samples and deltas for cgroup CPU, pressure and memory beside the wall time and the process CPU time. A readable line for each record goes to standard error and to `gate.log` in the log directory. The exit code is `0` when everything passed and was measured, `1` when a battery failed, and `2` for a usage, preflight or measurement failure. `python3 scripts/gate.py --help` lists the options.

To import the reference as a module elsewhere, install it with `python3 -m pip install .`.

## Optional `shrincs.py` bridge

Act I can compare its byte derivations with a live `shrincs.py` reference implementation. That module is not part of this repository. Every run reports the outcome on one line, `SHRINCS_BRIDGE_STATUS=<status>`.

| Status | Condition | Effect |
| --- | --- | --- |
| `standalone` | `PYTHON_NO_SHRINCS_IMPORT=1` is set | The module is not imported |
| `absent` | No `shrincs` module is on `sys.path` | The bridge is skipped and all other laws run |
| `exercised` | The module was imported and both bridge laws hold | Constants, address lengths, and a sign, verify and reject round trip are checked |

A `shrincs.py` that exists but fails to import, or that lacks one of its own dependencies, stops the run with an error and is never reported as absent. `python3 scripts/gate.py --require-shrincs` fails unless the status is `exercised`.

## What the evidence supports

| Evidence | Supports | Does not support |
| --- | --- | --- |
| Algebraic count or identity | The stated relation under its stated premises | Behavior of any implementation |
| Verified law | The relation for the symbols and finite cases that the law evaluates | A statement about all inputs, unless the law is symbolic in them |
| Parameterized size | A total for the supplied model parameters | The length of a serialized proof |
| Worst-case count | A ceiling for the stated tree shape and query count | Typical cost |
| Measured run | Observed behavior in the recorded environment | Other environments |
| Formal proof | Lean 4 (`v4.33.1`) checks 36 public theorems on slice geometry, frontier counts, singleton paths, sparse reconstruction, SHA-256 block counts, projection under compatible merges, checked fixed-width channel sums, signed 64-bit limb encoding and centered modular lifting | Cryptographic security and RV64IM semantics remain unformalized |

`native_coset_wire_bytes` is a parameterized model. It receives the number of frontier hashes per multiproof as an argument, `avg_col_frontier_hashes`, and its totals are conditional on that value. The values `495` and `678` used in Acts X and XII are supplied model parameters; they are neither measurements nor derived averages. The exact worst case for a binary column tree of depth `D` and `t` distinct queries is `f_max(D, t) = Σ_{h=0..D} min(t, 2^(D-h)) - 2t + 1`.

| Example | Supplied frontier hashes | Modeled total | Worst-case frontier | Total at the worst case |
| --- | --- | --- | --- | --- |
| Goldilocks reserve proof, 1 node | `495` | 45,364 B | `f_max(11, 145) = 546` | 48,628 B |
| Goldilocks reserve proof, 3 nodes | `495` | 81,684 B | `f_max(11, 145) = 546` | 88,212 B |
| Ring-LWE encapsulation bundle | `678` | 70,476 B | `f_max(13, 132) = 784` | 73,868 B |

The worst-case totals change only the frontier count and keep every other modeled component fixed.

## Tested environment

Base revision `30f2a9d3` was measured with Python 3.15.2, SymPy 1.14.0 and mypy 2.5.0 under `-W error`. It verified 79 laws without the live bridge, printed no warnings and type-checked cleanly, and each run of the reference used about 86 seconds of CPU time.

The law count of this tree, derived from its source, is 80 when the bridge status is `standalone` or `absent` and 82 when it is `exercised`. The summary line printed by `python3 scripts/gate.py` in `default.stdout.log` and `standalone.stdout.log` gives the measured count. The Python 3.10 floor follows from the use of `typing.TypeAlias` and is not a tested configuration.

## Relation to BIP-363

This repository, `avanturineluck/pq_slice_algebra`, is explanatory and separate from the normative BIP-363 text. The specification and its own reference material define the encodings, constants and consensus-facing behavior. Where this model and the specification differ, the specification is right and the difference is a defect here.

The model covers selected SHRINCS constructions and does not claim complete conformance. The weighted tree nodes, capability sheaves, contract tweaks, coset proofs and encryption examples are extensions developed here, and none of them is a BIP-363 requirement.

## Relation to Layr-Labs challenges

These notes compare the model with published challenge contracts at fixed revisions. Nothing in this repository is a submission to, or a certificate for, any of them.

- **`shrincs.golf` at `23a85bd2`:** the contract asks for a stateless, deterministic signature scheme with a 16-byte public key, while the BIP-363 composite key modeled here has 48 bytes. It requires strong unforgeability (SUF-CMA) with success probability at most `Q / 2^127` for `Q` hash calls in the random-oracle model, over a lifetime of `2^40` signing requests. Key generation and signing have compression tail budgets of 395,263 and 3,744,996. Each compression costs 130 cycles, and verification must satisfy `C <= 200*S` and `5024*N_verify <= 4121*S`, where `S` is the signature size in bytes, `C` the cycle bound and `N_verify` the compression count. The closest material is the framing in Act I, the chain arithmetic in Act IV and the `2^40` hypertree in Act VI. The stateful FXMSS half of SHRINCS in Act V has no counterpart in that contract.
- **`commit.golf` at `50c9c5c2`:** `submission/`, `submission-pareto/` and all four `submission-commit-golf-{64,96}-32-{product,pareto}/` directories contain `Solution.lean`, `claim.json` and `programs.json`. The directory listing alone gives no certificate result. The machine interface supplies private randomness through the `t0=2` system call, which `check` may not use, and passes opening positions sorted as little-endian `u64` values. The closest material is `climb_slice` and the column multiproofs. `verify_column_multiproof` reads the expected columns as a set, while `verify_native_coset` accepts only sorted, distinct query positions.
- **`recursion.fast` at `58c98d9a`:** the contract concerns recursive proofs over batches of Keccak-256 hashes with machine-checked knowledge soundness. The overlap is limited to general questions of transcript and proof representation. This repository has no recursive prover and makes no knowledge-soundness claim.
- **`hermite-svp` at `f07becf1`:** the overlap is limited to defensive integer representation. That contract uses signed, little-endian, multi-limb 64-bit integers, while this model uses signed bit planes modulo a prime and unsigned 16-bit limbs. This repository offers no lattice-reduction method.

See the [SHRINCS concordance](docs/shrincs-concordance.md), [commitment and recursion concordance](docs/commit-recursion-concordance.md) and [Hermite integer concordance](docs/hermite-integer-concordance.md) for the comparisons at these revisions.

## Security

This is a research and teaching reference. It is not constant-time, handles no real secrets safely, and has not been audited. Do not use it for production signing, custody or encryption. A passing run shows that the stated laws hold for the modeled terms; it does not prove the security of SHRINCS, of any extension, or of any implementation.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for the checks, the evidence and encoding conventions, and the open design proposals.

## License

[MIT No Attribution (`MIT-0`)](LICENSE). Copyright 2026 Avanturine Luck.
