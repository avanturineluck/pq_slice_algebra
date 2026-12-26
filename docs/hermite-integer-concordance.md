<!-- SPDX-License-Identifier: MIT-0 -->

# Integer encodings and round-trip boundaries

## 1. Authority and scope

[Layr-Labs/hermite-svp](https://github.com/Layr-Labs/hermite-svp/blob/f07becf105b498dd398432d0f7c419c0ffa5da71/README.md) at revision `f07becf105b498dd398432d0f7c419c0ffa5da71` defines the machine slots and buffer sizes. The examples from avanturineluck/pq_slice_algebra compare integer encodings and their round-trip boundaries only. They make no claim about a lattice-solving method or benchmark performance.

The upstream receipts retain exact integer counts and the original rational numerator and denominator alongside rounded display summaries. Rounded values can coincide for distinct inputs, so reproducing a size calculation starts from the exact quantities.

## 2. Three integer representations

A signed machine slot contains `w` unsigned 64-bit limbs, least significant first, with little-endian bytes in each limb. The full two's-complement range is `[-2^(64w - 1), 2^(64w - 1) - 1]`. Widening appends high bytes of 00 for nonnegative values and ff for negative values. The slot width and the permitted input magnitude are separate limits.

For positive bit width `b_e`, let `H = 2^(b_e - 1)`. The function `twos_comp_decompose_vec` accepts integers in `[-H, H - 1]` and returns bit planes least significant first. The sign plane has weight `-H` in `twos_comp_recompose_ring`, which returns residues modulo a positive modulus `p`. Given `v = val % p`, `center_lift_mod` returns `v - p` if `v > p // 2` and `v` otherwise.

For odd p the centered interval runs from `-(p // 2)` to `p // 2`. It contains the entire signed range exactly when `H <= p // 2`, equivalently `2^b_e < p`. Each residue has one representative there, and if the bound fails even the negative endpoint lies outside the interval.

At four bits, all values from -8 through 7 recover at p = 17. At p = 16 all sixteen residues are distinct, but the tie at 8 stays positive, so -8 lifts to +8. At p = 13 both -8 and 5 give residue 5 and lift to 5.

Act IX uses `_u64_to_limbs16` to split an unsigned 64-bit satoshi amount into four unsigned 16-bit limbs, least significant first. The function `_int_to_bits_le` lists bits from low to high. In the three-addend example, `LimbCarryRangeOp` constrains the limb bits and `LimbBalanceConservationOp` links adjacent columns with four-bit unsigned carries. Both sides of each column equation must stay below the modulus for modular equality to imply integer equality. The sum is at most `3 * 65535 + 15` and the target limb plus outgoing carry contribution is at most `65535 + 65536 * 15`. Both bounds fit below the example prime 16,465,921. The description “under 64 bits” alone supplies no lower bound sufficient for these equations.

## 3. Buffer and fixed-space sizing

Here p denotes precision, k denotes dimension and `ceildiv` rounds division upward. The input begins with an unsigned 64-bit little-endian k followed by k² signed entries in row-major order. The output contains k signed coordinates. Each entry has magnitude below `2^b`.

```text
b = ceildiv(p, 4) + 16
input_limbs = ceildiv(b + 1, 64)
c = ceildiv(gammaNumerator, gammaDenominator)
output_limbs = ceildiv(b + 10 + bit_length(c) + 1, 64)
input_bytes = 8 * (1 + k*k*input_limbs)
output_bytes = 8 * k * output_limbs
fixed_bits = 33 * 64 + 8 * (code_bytes + data_bytes + input_bytes + output_bytes)
```

The fixed count includes 32 registers and the program counter. These layout examples use `c = 2`, `bit_length(c) = 2` and `code_bytes = data_bytes = 0`, excluding scratch space.

| k | p | b | input_limbs | output_limbs | input_bytes | output_bytes | fixed_bits |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 2 | 17 | 1 | 1 | 40 | 16 | 2560 |
| 2 | 400 | 116 | 2 | 3 | 72 | 48 | 3072 |
| 400 | 400 | 116 | 2 | 3 | 2560008 | 9600 | 20558976 |
| 1024 | 1024 | 272 | 5 | 5 | 41943048 | 40960 | 335874176 |

## 4. Deterministic boundary fixtures

Hex pairs appear in increasing byte address order. The value 2^63 needs a second limb because its low limb alone would set the sign bit.

| value | w | little-endian hex |
| --- | --- | --- |
| 0 | 1 | 0000000000000000 |
| 1 | 1 | 0100000000000000 |
| -1 | 1 | ffffffffffffffff |
| 9223372036854775807 | 1 | ffffffffffffff7f |
| -9223372036854775808 | 1 | 0000000000000080 |
| 9223372036854775808 | 2 | 00000000000000800000000000000000 |
| -170141183460469231731687303715884105728 | 2 | 00000000000000000000000000000080 |
| 170141183460469231731687303715884105727 | 2 | ffffffffffffffffffffffffffffff7f |

The Act IX inputs va, vb and vc sum to vt, or 21 million BTC. Each column adds the incoming carry to the three input limbs. Division by 65536 gives the outgoing carry and leaves the target limb as remainder. The internal carries are `[1, 1, 1]` with zero initial and final carry.

| name | satoshis | limb_0 | limb_1 | limb_2 | limb_3 |
| --- | --- | --- | --- | --- | --- |
| va | 950000000123456 | 16960 | 7307 | 24581 | 3 |
| vb | 750000000654321 | 56305 | 64414 | 43550 | 2 |
| vc | 399999999222223 | 8655 | 16861 | 27596 | 1 |
| vt | 2100000000000000 | 16384 | 23047 | 30192 | 7 |
