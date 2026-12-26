<!-- SPDX-License-Identifier: MIT-0 -->
# SHRINCS framing and verification costs

## 1. Authority and scope

| Source | What it determines |
| --- | --- |
| BIP-363 | The external specification defines protocol encodings and behavior. Its text is external to this repository. |
| avanturineluck/pq_slice_algebra | The symbolic model explains selected constructions and introduces independent extensions. The classifications below describe correspondence inferred from the model. |
| [Layr-Labs/shrincs.golf](https://github.com/Layr-Labs/shrincs.golf/blob/23a85bd26d7dcafa2be1dc2492bf3ab50a194fc4/RULES.md) | Revision `23a85bd26d7dcafa2be1dc2492bf3ab50a194fc4` specifies deterministic stateless RV64IM execution and certificate obligations with `leanprover/lean4:v4.33.1`. |

This repository supplies explanatory examples only. It makes no submission or certificate claim.

## 2. Act I SHA-256 frames

Each row gives a `CallFrame` before padding. Offsets are zero-based and inclusive. The two address columns map to `adrs_type` and `adrs_sub`, with a dash for absence. A variable row reports costs at the displayed example length. The last two numeric columns map to `online_compressions` and `uncached_blocks`.

| name | bytes_0_15 | bytes_16_31 | adrs_type | adrs_sub | total_len | variable_len | online_blocks | uncached_blocks | classification |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| F_sl_wots | pk_seed | zeros16 | 0 SL_WOTS_TW_HASH | - | 102 | False | 1 | 2 | BIP-363 stateless |
| T_sl | pk_seed | zeros16 | 1 SL_WOTS_TW_PK | - | 646 | False | 10 | 11 | BIP-363 stateless |
| H_sl_xmss | pk_seed | zeros16 | 2 SL_XMSS_TREE | - | 118 | False | 1 | 2 | BIP-363 stateless |
| F_sl_fors | pk_seed | zeros16 | 3 SL_FORS_TREE | - | 102 | False | 1 | 2 | BIP-363 stateless |
| H_sl_fors | pk_seed | zeros16 | 3 SL_FORS_TREE | - | 118 | False | 1 | 2 | BIP-363 stateless |
| T_k | pk_seed | zeros16 | 4 SL_FORS_ROOTS | - | 246 | False | 3 | 4 | BIP-363 stateless |
| PRF_sl_wots | pk_seed | zeros16 | 5 SL_WOTS_TW_PRF | - | 102 | False | 1 | 2 | BIP-363 stateless |
| PRF_sl_fors | pk_seed | zeros16 | 6 SL_FORS_PRF | - | 102 | False | 1 | 2 | BIP-363 stateless |
| F_sf_wots | pk_seed | zeros16 | 16 SF_WOTS_C_HASH | - | 102 | False | 1 | 2 | BIP-363 stateful |
| T_sf_r0 | pk_seed | zeros16 | 17 SF_WOTS_C_PK | - | 598 | False | 9 | 10 | BIP-363 stateful |
| H_sf_fxmss | pk_seed | zeros16 | 18 SF_FXMSS_TREE | - | 118 | False | 1 | 2 | BIP-363 stateful |
| H_tweak_min | pk_seed | zeros16 | 19 SF_CONTRACT_TWEAK | 0 | 104 | True | 1 | 2 | pq_slice_algebra extension |
| H_sl_anchor_r1 | pk_seed | zeros16 | 20 SF_SL_ANCHOR | 0 | 104 | False | 1 | 2 | pq_slice_algebra extension |
| H_sl_seed | pk_seed | zeros16 | 20 SF_SL_ANCHOR | 1 | 86 | False | 1 | 2 | pq_slice_algebra extension |
| PRF_sf_wots | pk_seed | zeros16 | 21 SF_WOTS_C_PRF | - | 102 | False | 1 | 2 | BIP-363 stateful |
| H_grind | pk_seed | zeros16 | 22 SF_WOTS_C_GRIND | - | 116 | False | 1 | 2 | BIP-363 stateful |
| H_inner_cap | pk_seed | zeros16 | 23 SF_INNER_CAP_TREE | - | 150 | False | 2 | 3 | pq_slice_algebra extension |
| H_rs_col_leaf | pk_seed | zeros16 | 24 SF_RS_COL_TREE | 0 | 102 | True | 1 | 2 | pq_slice_algebra extension |
| H_rs_col_node | pk_seed | zeros16 | 24 SF_RS_COL_TREE | 1 | 150 | False | 2 | 3 | pq_slice_algebra extension |
| H_msg_sl_outer | R | pk_seed | - | - | 68 | False | 2 | 2 | BIP-363 outer/PRF |
| H_msg_sf_outer | R | pk_seed | - | - | 73 | False | 2 | 2 | BIP-363 outer/PRF |
| PRF_msg_sl_ipad | sk_prf^36 | ipad_00 | - | - | 130 | True | 3 | 3 | BIP-363 outer/PRF |
| PRF_msg_sf_ipad | sk_prf^36 | ipad_FF | - | - | 139 | True | 3 | 3 | BIP-363 outer/PRF |
| PRF_msg_sl_opad | sk_prf^5c | opad_00 | - | - | 96 | False | 2 | 2 | BIP-363 outer/PRF |
| PRF_msg_sf_opad | sk_prf^5c | opad_FF | - | - | 96 | False | 2 | 2 | BIP-363 outer/PRF |
| H_bound_msg | tag_bnd_0_15 | tag_bnd_16_31 | - | - | 146 | True | 2 | 3 | pq_slice_algebra extension |
| H_0mpc_commit | tag_cmt_0_15 | tag_cmt_16_31 | - | - | 134 | True | 2 | 3 | pq_slice_algebra extension |
| H_rs_fs_var | tag_fs_0_15 | tag_fs_16_31 | - | 0 | 384 | True | 6 | 7 | pq_slice_algebra extension |
| H_rs_fs_grind | tag_fs_0_15 | tag_fs_16_31 | - | 1 | 101 | False | 1 | 2 | pq_slice_algebra extension |

The seeded prefix is 16 bytes of pk_seed followed by 48 zero bytes. ADRS follows with one layer byte, eight tree bytes, one type byte and twelve payload bytes. H_grind retains ADRS[:10] because the payload is fixed zero. The remaining fields occupy 32, 8 and 2 bytes in order. With padding, 116 B needs one online block and the full 128 B needs two.

T₊ has room for 33 more bytes because 598 + 33 + 9 = 640. For 0 <= B_v <= 33 the cached cost is nine blocks. Byte 34 raises it to ten.

Outer lengths satisfy 68 < 73 < 86 even for equal randomizers and a zero seed. Type 3 separates F_sl_fors and H_sl_fors by length (102 and 118 B). Type 24 separates the variable leaf from the 150 B node by subtags 0 and 1 even when lengths coincide.

## 3. Compression accounting

SHA-256 appends a marker, zero fill and an unsigned 64-bit big-endian bit length. For L bytes the uncached count is ceil((L + 9)/64). Reusing the first 64 B of seeded or tagged inputs gives C_online(L) = ceil((L - 55)/64). For a 32 B message Act V gives Cost_SF(Δ) = 254 + Δ. Recomputing the seed block adds 240 chain prefixes, one grind prefix, one leaf prefix and Δ parent prefixes, giving 496 + 2Δ.

The shared random oracle accepts HASH(input, n, output) with n = 64k bytes for positive k. One call returns 32 B and charges k compressions at 130 cycles each. The interface supplies neither SHA-256 padding nor a cross-call midstate cache.

Every verification including rejection must satisfy C <= 200 * S and 5024 * N_verify <= 4121 * S, or at most 4121/5024 ≈ 0.820263 compressions per byte. Using the model's 5,777 B stateless signature solely for scale, floor(4121 * 5777 / 5024) = 4738 and 200 * 5777 = 1155400. At that compression ceiling 1155400 - 4738 * 130 = 539460 cycles remain for other instructions.

## 4. Chains, state and lifetime

WOTS+C uses 32 base-16 chains. Accepted digits sum to 240, leaving 32 × 15 − 240 = 240 verifier steps with zero variance. WOTS-TW uses 35 chains, with base minimum 467, five-layer spread 5 × 465 = 2325, and maximum 467 + 5 × 465 = 2792. Act VI combines ten height-13 FORS trees with five height-9 hypertree layers (45 levels) at a modeled signing volume of 2^40.

Stateful FXMSS has conditional lengths Size_SF(1) = 548 B and Size_SF(255) = 4615 B. Shape and depth enter seed derivation even at the shared coordinate (254, 1). The composite model uses 48 B for (pk_seed, ρ₀, ρ₊). The stateless contract uses a 16 B public key and one declared S across signatures. It has no stateful allocation interface.

The classical single-user SUF-CMA target is Q / 2^127 for Q total oracle calls. LIFETIME = 2^40 counts signing requests including failures. BUDGET_KEYGEN = 395263 and BUDGET_SIGN = 3744996 parameterize exponential moment bounds with COMPRESSION_TAIL_PARAMETER = 16. Completeness uses FAILURE = 2^-128. Each image must stay below MAX_PROGRAM_BYTES = 2^20 bytes and every execution below CYCLE_LIMIT = 2^36 cycles.

## 5. Deterministic reference vectors

Hash the ASCII tag bytes without a terminator. The BIP-340 prefix repeats the digest twice. The final column selects bytes 16 through 31 of the first copy. These three slices differ from one another and from the 16-byte repetitions of 0x00, 0x36, 0xC9, 0x5C and 0xA3.

| Tag | SHA-256 | [16:32] |
| --- | --- | --- |
| BIP363/BoundMsg | eca9ce94a9ae49804d2aafcbbc8e68475408925d9e68efab1e9b366b3f2a8291 | 5408925d9e68efab1e9b366b3f2a8291 |
| BIP363/0MPCCommit | a037cfe34c974f2226be7cd8291247211fc76814a70cc96af096c4ecb01dde2d | 1fc76814a70cc96af096c4ecb01dde2d |
| BIP363/RsSliceFS | 9f9c23b3ce42546811703bec876e222b21d3280c9bef6fdeeb025ef304cb1674 | 21d3280c9bef6fdeeb025ef304cb1674 |

Act IV uses the coefficient of degree 240 in (1 + z + … + z^15)^32 and counts digit strings by inclusion–exclusion with N_240 = 5181241160064611531897369560287267312. Under independent uniform trials, 2^128 / N_240 ≈ 65.6758402878 trials and log2((1 - N_240 / 2^128)^65536) ≈ -1450.69578942.

Each path lists siblings from leaf to root. In UXMSS(2), A and B occupy (253, 0) and (253, 1), P is their parent at (254, 0), and D occupies (254, 1). In BXMSS(1), E and F occupy (254, 0) and (254, 1). Both shapes end at (255, 0).

| Shape | Counter | Coordinate | Leaf | Siblings | Length |
| --- | --- | --- | --- | --- | --- |
| UXMSS(2) | 0 | (254, 1) | D | P | 1 |
| UXMSS(2) | 1 | (253, 1) | B | A D | 2 |
| UXMSS(2) | 2 | (253, 0) | A | B D | 2 |
| BXMSS(1) | 0 | (254, 0) | E | F | 1 |
| BXMSS(1) | 1 | (254, 1) | F | E | 1 |

## 6. Optional reference bridge

With PYTHON_NO_SHRINCS_IMPORT=1 the bridge skips import and prints `SHRINCS_BRIDGE_STATUS=standalone`. A missing top-level shrincs module yields `SHRINCS_BRIDGE_STATUS=absent`. A successful comparison checks constants, address lengths, deterministic UXMSS(2) key generation, three sign/verify examples and rejection after message or context changes before reporting `SHRINCS_BRIDGE_STATUS=exercised`. Import failures within a present module and failed comparisons propagate as errors.
