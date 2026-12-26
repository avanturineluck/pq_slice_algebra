<!-- SPDX-License-Identifier: MIT-0 -->
# Column openings and coset proof representation

## 1. Authority and scope

[Layr-Labs/commit.golf](https://github.com/Layr-Labs/commit.golf/blob/50c9c5c2036399825f78b90d0d49427744f5bc40/RULES.md) at `50c9c5c2036399825f78b90d0d49427744f5bc40` defines the vector commitment contract. [The commit.golf tree at 50c9c5c2036399825f78b90d0d49427744f5bc40](https://github.com/Layr-Labs/commit.golf/tree/50c9c5c2036399825f78b90d0d49427744f5bc40) lists `Solution.lean`, `claim.json` and `programs.json` in `submission/`, `submission-pareto/` and each of the four `submission-commit-golf-{64,96}-32-{product,pareto}` directories. File presence alone gives no certificate result.

[Layr-Labs/recursion.fast](https://github.com/Layr-Labs/recursion.fast/blob/58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13/README.md) at `58c98d9ae4a8b44c6fe79f7a75d7cfe06b75bc13` describes recursive proving and its benchmark. The examples in `avanturineluck/pq_slice_algebra` explain opening geometry and proof components only. This repository makes no submission, conformance, hiding, binding, Keccak, extractor, signed-oracle or assembly-performance claim.

## 2. Opening geometry and the commitment interface

For a complete binary tree of depth D and t distinct leaves with 1 ≤ t ≤ 2^D, each level h of the spine contains at most min(t, 2^(D−h)) nodes. Spreading the leaves across subtrees attains those bounds together. Counting missing siblings gives f_max(D, t) = Σ_{h=0..D} min(t, 2^(D−h)) − 2t + 1. An aligned block of 2^r leaves fills a subtree and needs one sibling at each level above it, giving f_min(D, 2^r) = D − r. A dash limits the minimum column to that case.

| D | t | f_min | f_max |
| --- | --- | --- | --- |
| 24 | 128 | 17 | 2176 |
| 11 | 145 | - | 546 |
| 13 | 132 | - | 784 |
| 3 | 3 | - | 4 |
| 3 | 2 | 2 | 4 |

The scored opening selects 128 positions among 2^24 leaves. The binary frontier counts hashes for a particular tree shape. The contract prices proof bytes and machine work and leaves the internal tree shape open. Its hiding experiment includes t = 0. The Python helpers `open_column_multiproof` and `climb_slice` require a nonempty selection.

In an eight-leaf tree, coordinate (h, j) denotes node j at height h above the leaves. Each selected column contributes its ancestors to the spine. A sibling outside that union contributes one frontier hash.

| columns | hashes | frontier |
| --- | --- | --- |
| [0, 1] | 2 | (1, 1), (2, 1) |
| [0, 2, 4] | 4 | (0, 1), (0, 3), (0, 5), (1, 3) |
| [0, 1, 5] | 3 | (0, 4), (1, 1), (1, 3) |

`verify_column_multiproof` sorts and deduplicates `expected_cols`. Reconstruction checks the `ColumnMultiproof` against its own `code_root`. Passing an independently authenticated `expected_root` also checks which tree the caller intended to open. In a native proof, `verify_native_coset` rejects duplicate or unsorted `query_cols`. The commitment contract supplies positions in sorted order as unsigned 64-bit little-endian indices.

A capability sheaf adds another tree above the column roots. `SheafSliceMonoid` accepts 1 ≤ cap_depth ≤ 8. A capability opening identifies selected roots and supplies hashes for occupied frontier branches, so its cost depends on the capability layout.

## 3. Coset proofs and the recursive interface

A tower stores a base element in base_bytes and an extension element in ext_deg times that width. The last column gives the integer part of log₂(p^ext_deg).

| tower | prime | ext_deg | base_bytes | ext_bytes | floor_log2 |
| --- | --- | --- | --- | --- | --- |
| SYM_40961_EXT2 | 40961 | 2 | 2 | 4 | 30 |
| CAT1_24B_EXT5 | 16465921 | 5 | 3 | 15 | 119 |
| GOLDILOCKS_64B_EXT2 | 18446744069414584321 | 2 | 8 | 16 | 127 |

| geometry | col_depth | n_cols | omega | c_shift | max_coset_n | mask_deg | queries_t | d_max | grind_bits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| SYM_GEOM_32 | 5 | 32 | 19808 | 27 | 8 | 5 | 3 | 16 | 0 |
| CAT1_FAST_256 | 8 | 256 | 6926349 | 11 | 64 | 10 | 6 | 82 | 4 |
| CAT1_KEM_PROD_8192 | 13 | 8192 | 3617285 | 11 | 1024 | 133 | 132 | 1288 | 16 |
| GOLDILOCKS_POR_PROD_2048 | 11 | 2048 | 455906449640507599 | 7 | 64 | 146 | 145 | 354 | 16 |

For κ_n = c · ⟨ω_n⟩ with ω_n of order n and c = c_shift, each power contributes a factor c^k. Summing the geometric series gives ∑_{x ∈ κ_n} x^k = n · c^k · 𝟙[k ≡ 0 mod n] in the base field. For example, `SYM_GEOM.coset_points(4) = (27, 23958, 40934, 17003)`.

The vanishing polynomial is Z_κ_n(X) = X^n − c^n. With the same shift, divisibility of the slot counts gives divisibility of the binomials by the difference of powers identity. In `CAT1_KEM_PROD_GEOM`, Z_κ_16 divides Z_κ_64 and Z_κ_64 divides Z_κ_1024.

For `GOLDILOCKS_POR_PROD_2048` with `sys_coset_n = 64` and one witness per committed node, `native_coset_wire_bytes` models the proof size. Each frontier hash contributes 32 bytes per opening. The input 495 is a supplied parameter with no measured or derived average behind it. The alternative 546 is the maximum for 145 distinct queries at depth 11. The totals are conditional byte counts. With zero extra ciphertext bytes, proof_bytes equals total_bytes.

The table shows `fs_and_nonce_bytes` as a derived component. The function includes its 36 bytes (32 for the transcript and 4 for the nonce) in both `proof_bytes` and `total_bytes` and omits the component from the returned dictionary keys.

| nodes | avg_col_frontier_hashes | g_sum_bytes | q_lde_bytes | node_mps_bytes | wit_mp_bytes | fs_and_nonce_bytes | total_bytes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 495 | 1008 | 5680 | 17000 | 21640 | 36 | 45364 |
| 1 | 546 | 1008 | 5680 | 18632 | 23272 | 36 | 48628 |
| 3 | 495 | 1008 | 5680 | 51000 | 23960 | 36 | 81684 |
| 3 | 546 | 1008 | 5680 | 55896 | 25592 | 36 | 88212 |

`_term_sha256` hashes symbolic terms for transcript reproducibility within the Python reference. Its scope excludes a cross-language ABI. The recursive contract requires Ethereum Keccak-256, folding 16 batches into a continuing proof, a Lean extractor and byte-for-byte agreement between timed and signed-oracle executions. The x86-64 benchmark allows 8 GiB for the prover, 1 MiB per output and 64 ms for verification under its median timing rule. These obligations lie outside the symbolic proof and size model.
