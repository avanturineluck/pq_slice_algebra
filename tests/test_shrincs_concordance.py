# SPDX-License-Identifier: MIT-0
"""Check the published examples against the symbolic model."""

import hashlib
import math
from pathlib import Path
import unittest

import sympy as sp

import pq_slice_algebra as psa


DOC = Path(__file__).resolve().parents[1] / "docs" / "shrincs-concordance.md"


def rows(prefix: str) -> list[list[str]]:
    return [
        [cell.strip() for cell in line[1:-1].split("|")]
        for line in DOC.read_text(encoding="utf-8").splitlines()
        if line.startswith(prefix)
    ]


class ShrincsConcordanceTest(unittest.TestCase):
    def test_doc_exists_and_contains_all_29_frame_names(self) -> None:
        self.assertTrue(DOC.is_file())
        lengths = {
            "F_sl_wots": 102, "T_sl": 646, "H_sl_xmss": 118,
            "F_sl_fors": 102, "H_sl_fors": 118, "T_k": 246,
            "PRF_sl_wots": 102, "PRF_sl_fors": 102,
            "F_sf_wots": 102, "T_sf_r0": 598, "H_sf_fxmss": 118,
            "H_tweak_min": 104, "H_sl_anchor_r1": 104, "H_sl_seed": 86,
            "PRF_sf_wots": 102, "H_grind": 116, "H_inner_cap": 150,
            "H_rs_col_leaf": 102, "H_rs_col_node": 150,
            "H_msg_sl_outer": 68, "H_msg_sf_outer": 73,
            "PRF_msg_sl_ipad": 130, "PRF_msg_sf_ipad": 139,
            "PRF_msg_sl_opad": 96, "PRF_msg_sf_opad": 96,
            "H_bound_msg": 146, "H_0mpc_commit": 134,
            "H_rs_fs_var": 384, "H_rs_fs_grind": 101,
        }
        frames = [row for row in rows("| ") if len(row) == 10 and row[0] not in {"name", "---"}]
        self.assertEqual(len(frames), 29)
        self.assertCountEqual([row[0] for row in frames], list(lengths))
        for name, first, second, kind, sub, length, variable, online, full, group in frames:
            with self.subTest(name=name):
                address = None
                if kind != "-":
                    number, constant = kind.split()
                    address = int(number)
                    self.assertEqual(address, getattr(psa, constant))
                self.assertIn(variable, ("True", "False"))
                frame = psa.CallFrame(
                    name, first, second, address, None if sub == "-" else int(sub),
                    lengths[name], variable == "True",
                )
                self.assertEqual(int(length), frame.total_len)
                self.assertEqual(int(online), frame.online_compressions)
                self.assertEqual(int(full), frame.uncached_blocks)
                self.assertTrue(group)

    def test_bip340_tag_digests_and_domain_separation(self) -> None:
        tags = (psa.TAG_BOUND_MSG, psa.TAG_0MPC_COMMIT, psa.TAG_RS_FIAT_SHAMIR)
        expected = (
            "eca9ce94a9ae49804d2aafcbbc8e68475408925d9e68efab1e9b366b3f2a8291",
            "a037cfe34c974f2226be7cd8291247211fc76814a70cc96af096c4ecb01dde2d",
            "9f9c23b3ce42546811703bec876e222b21d3280c9bef6fdeeb025ef304cb1674",
        )
        vectors = rows("| BIP363/")
        self.assertEqual(len(vectors), 3)
        halves: set[bytes] = set()
        for tag, digest in zip(tags, expected):
            actual = hashlib.sha256(tag).digest()
            self.assertEqual(actual.hex(), digest)
            self.assertIn([tag.decode("ascii"), digest, actual[16:32].hex()], vectors)
            halves.add(actual[16:32])
        self.assertEqual(len(halves), 3)
        self.assertTrue(halves.isdisjoint(bytes([b]) * 16 for b in (0, 0x36, 0xC9, 0x5C, 0xA3)))

    def test_grind_truncation_and_block9_slack_boundaries(self) -> None:
        for width, length, cost in ((10, 116, 1), (22, 128, 2)):
            frame = psa.CallFrame(
                "H_grind", "pk_seed", "zeros16", psa.SF_WOTS_C_GRIND, None,
                64 + width + 32 + 8 + 2,
            )
            self.assertEqual(frame.total_len, length)
            self.assertEqual(frame.online_compressions, cost)
        for extra in range(34):
            self.assertEqual(int(psa.online_blocks(598 + extra)), 9)
        self.assertEqual(int(psa.online_blocks(598 + 34)), 10)

    def test_chain_arithmetic_and_shrincs_golf_ceilings(self) -> None:
        doc = DOC.read_text(encoding="utf-8")
        count = sum(
            (-1) ** j * math.comb(32, j) * math.comb(271 - 16 * j, 31)
            for j in range(16)
        )
        self.assertTrue(2**121 < count < 2**122)
        self.assertIn(f"N_240 = {count}.", doc)
        self.assertAlmostEqual(2**128 / count, 65.6758402878, places=8)
        self.assertAlmostEqual(65536 * math.log2(1 - count / 2**128), -1450.69578942, places=7)
        self.assertEqual(467 + 5 * 465, 2792)
        self.assertIn("467 + 5 × 465 = 2792", doc)
        size = 5777
        compressions = 4121 * size // 5024
        cycles = 200 * size
        remaining = cycles - 130 * compressions
        self.assertEqual((compressions, cycles, remaining), (4738, 1155400, 539460))
        self.assertIn(f"{cycles} - {compressions} * 130 = {remaining}", doc)

    def test_fxmss_climb_uxmss2_and_bxmss1_paths(self) -> None:
        seed, a, b, d, e, f = sp.symbols("seed A B D E F")
        parent = psa.ℋ_fxmss(seed, 254, 0, a, b)
        ux = psa.ℋ_fxmss(seed, 255, 0, parent, d)
        bx = psa.ℋ_fxmss(seed, 255, 0, e, f)
        nodes: dict[str, sp.Basic] = {"A": a, "B": b, "P": parent, "D": d, "E": e, "F": f}
        paths = rows("| UXMSS(") + rows("| BXMSS(")
        expected = [
            ("UXMSS(2)", "0", 254, 1, 1, ux),
            ("UXMSS(2)", "1", 253, 1, 2, ux),
            ("UXMSS(2)", "2", 253, 0, 2, ux),
            ("BXMSS(1)", "0", 254, 0, 1, bx),
            ("BXMSS(1)", "1", 254, 1, 1, bx),
        ]
        self.assertEqual(len(paths), len(expected))
        for row, (shape, counter, level, index, depth, root) in zip(paths, expected):
            with self.subTest(shape=shape, counter=counter):
                self.assertEqual(row[:3], [shape, counter, f"({level}, {index})"])
                auth = [nodes[label] for label in row[4].split()]
                self.assertEqual(len(auth), depth)
                self.assertEqual(int(row[5]), depth)
                self.assertEqual(psa.fxmss_climb(seed, level, index, nodes[row[3]], auth), root)
