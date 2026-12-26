# SPDX-License-Identifier: MIT-0
"""Check integer layouts and recovery boundaries against the published tables."""

from pathlib import Path
import unittest

import pq_slice_algebra as psa


DOC = Path(__file__).resolve().parents[1] / "docs" / "hermite-integer-concordance.md"


def encode_twos_le64(val: int, limbs: int) -> bytes:
    if limbs < 1:
        raise ValueError("A signed slot needs at least one limb")
    return val.to_bytes(8 * limbs, "little", signed=True)


def decode_twos_le64(buf: bytes) -> int:
    if not buf or len(buf) % 8:
        raise ValueError("Expected a positive whole number of 64-bit limbs")
    return int.from_bytes(buf, "little", signed=True)


class HermiteIntegerConcordanceTest(unittest.TestCase):
    def rows(self, header: str) -> list[list[str]]:
        lines = DOC.read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines.count(header), 1)
        start = lines.index(header)
        columns = header.count("|") - 1
        self.assertEqual(lines[start + 1], "| --- " * columns + "|")
        result: list[list[str]] = []
        for line in lines[start + 2:]:
            if not line:
                break
            self.assertTrue(line.startswith("| ") and line.endswith(" |"), line)
            cells = line[2:-2].split(" | ")
            self.assertEqual(len(cells), columns)
            result.append(cells)
        return result

    def test_signed_slots(self) -> None:
        rows = self.rows("| value | w | little-endian hex |")
        values = (0, 1, -1, 2**63 - 1, -(2**63), 2**63, -(2**127), 2**127 - 1)
        self.assertEqual([int(row[0]) for row in rows], list(values))
        for value, width, hex_bytes in rows:
            val, limbs = int(value), int(width)
            with self.subTest(val=val):
                self.assertEqual(limbs, 1 if -(2**63) <= val < 2**63 else 2)
                buf = encode_twos_le64(val, limbs)
                self.assertEqual(buf.hex(), hex_bytes)
                self.assertEqual(decode_twos_le64(bytes.fromhex(hex_bytes)), val)
                extension = b"\xff" if val < 0 else b"\x00"
                wider = encode_twos_le64(val, limbs + 1)
                self.assertEqual(wider, buf + extension * 8)
                self.assertEqual(decode_twos_le64(wider), val)
                bound = 1 << (64 * limbs - 1)
                for outside in (-bound - 1, bound):
                    with self.assertRaises(OverflowError):
                        encode_twos_le64(outside, limbs)
                if limbs == 2:
                    with self.assertRaises(OverflowError):
                        encode_twos_le64(val, 1)

    def test_buffer_sizes(self) -> None:
        rows = self.rows(
            "| k | p | b | input_limbs | output_limbs | input_bytes | output_bytes | fixed_bits |"
        )
        layouts = [(2, 2), (2, 400), (400, 400), (1024, 1024)]
        self.assertEqual([(int(row[0]), int(row[1])) for row in rows], layouts)
        c = psa.ceildiv(2, 1)
        for (k, p), row in zip(layouts, rows):
            with self.subTest(k=k, p=p):
                b = psa.ceildiv(p, 4) + 16
                inputs = psa.ceildiv(b + 1, 64)
                outputs = psa.ceildiv(b + 10 + c.bit_length() + 1, 64)
                input_bytes = 8 * (1 + k * k * inputs)
                output_bytes = 8 * k * outputs
                fixed_bits = 33 * 64 + 8 * (input_bytes + output_bytes)
                self.assertEqual(
                    list(map(int, row[2:])),
                    [b, inputs, outputs, input_bytes, output_bytes, fixed_bits],
                )

    def test_centered_recovery(self) -> None:
        values = tuple(range(-8, 8))
        planes = psa.twos_comp_decompose_vec(values, 4)
        for outside in (-9, 8):
            with self.assertRaises(ValueError):
                psa.twos_comp_decompose_vec((outside,), 4)
        for p in (17, 16, 13):
            with self.subTest(p=p):
                residues = [int(x) for x in psa.twos_comp_recompose_ring(planes, p)]
                self.assertEqual(residues, [v % p for v in values])
                self.assertEqual(len(set(residues)), min(p, 16))
                lifted = [psa.center_lift_mod(v, p) for v in residues]
                if p == 17:
                    self.assertEqual(lifted, list(values))
                elif p == 16:
                    self.assertEqual(lifted, [8, *range(-7, 8)])
                else:
                    self.assertEqual(lifted[0], 5)
                    self.assertEqual(residues[0], residues[values.index(5)])

    def test_satoshi_limbs_and_carries(self) -> None:
        rows = self.rows("| name | satoshis | limb_0 | limb_1 | limb_2 | limb_3 |")
        self.assertEqual([row[0] for row in rows], ["va", "vb", "vc", "vt"])
        amounts = [950_000_000_123_456, 750_000_000_654_321, 399_999_999_222_223, 2_100_000_000_000_000]
        self.assertEqual([int(row[1]) for row in rows], amounts)
        vectors = [psa._u64_to_limbs16(amount) for amount in amounts]
        for row, amount, limbs in zip(rows, amounts, vectors):
            self.assertEqual(tuple(map(int, row[2:])), limbs)
            bits = [int(bit) for bit in psa._int_to_bits_le(amount, 64)]
            self.assertEqual(bits, [(amount >> i) & 1 for i in range(64)])

        carry = 0
        carries: list[int] = []
        for a, b, c, total in zip(*vectors):
            carry, remainder = divmod(a + b + c + carry, 1 << 16)
            self.assertEqual(remainder, total)
            carries.append(carry)
        self.assertEqual(carries[:-1], [1, 1, 1])
        self.assertEqual(carries[-1], 0)
        self.assertIn(f"internal carries are `{carries[:-1]}`", DOC.read_text(encoding="utf-8"))
