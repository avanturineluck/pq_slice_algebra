# SPDX-License-Identifier: MIT-0
"""Check the opening and proof examples against the symbolic reference."""

from dataclasses import replace
from pathlib import Path
import unittest

import sympy as sp

import pq_slice_algebra as psa


DOC = Path(__file__).resolve().parents[1] / "docs" / "commit-recursion-concordance.md"


def table(header: str) -> list[list[str]]:
    lines = DOC.read_text(encoding="utf-8").splitlines()
    heading = "| " + " | ".join(header.split()) + " |"
    if lines.count(heading) != 1:
        raise ValueError(f"Expected one table headed {heading}")
    start = lines.index(heading)
    width = len(header.split())
    if lines[start + 1] != "| " + "--- | " * (width - 1) + "--- |":
        raise ValueError(f"Invalid separator for {heading}")
    rows: list[list[str]] = []
    for line in lines[start + 2:]:
        if not line:
            break
        cells = line[1:-1].split("|")
        if not line.startswith("|") or not line.endswith("|") or len(cells) != width:
            raise ValueError(line)
        rows.append([cell.strip() for cell in cells])
    return rows


class CommitRecursionConcordanceTest(unittest.TestCase):
    def test_frontier_extremes(self) -> None:
        rows = table("D t f_min f_max")
        cases = [(24, 128), (11, 145), (13, 132), (3, 3), (3, 2)]
        self.assertEqual([(int(d), int(t)) for d, t, _, _ in rows], cases)
        for depth, count, low, high in rows:
            d, t = int(depth), int(count)
            spine = sum(min(t, 1 << (d - h)) for h in range(d + 1))
            self.assertEqual(int(high), spine - 2 * t + 1)
            self.assertEqual(low, "-" if t & (t - 1) else str(d - (t.bit_length() - 1)))

    def test_column_openings(self) -> None:
        geom = replace(psa.SYM_GEOM, n_cols=8, col_depth=3, omega=pow(
            psa.SYM_GEOM.omega, 4, psa.SYM_GEOM.tower.prime
        ), max_coset_n=2, mask_deg=2, queries_t=1)
        seed = sp.Symbol("seed")
        tree = psa.build_column_tree(geom, seed, sp.Symbol("tag"), 0, tuple(map(sp.Integer, range(8))))
        rows = table("columns hashes frontier")
        self.assertEqual([row[0] for row in rows], ["[0, 1]", "[0, 2, 4]", "[0, 1, 5]"])
        for selection, count, frontier in rows:
            cols = [int(i) for i in selection[1:-1].split(", ")]
            mp = psa.open_column_multiproof(tree, cols)
            self.assertEqual(len(mp.frontier_hashes), int(count))
            self.assertEqual(", ".join(map(str, sorted(mp.frontier_hashes))), frontier)
            self.assertTrue(psa.verify_column_multiproof(
                geom, seed, mp, [*reversed(cols), cols[0]], expected_root=tree.root
            ))
        with self.assertRaises(AssertionError):
            psa.open_column_multiproof(tree, [])
        proof = psa.open_column_multiproof(tree, [0, 1])
        self.assertFalse(psa.verify_column_multiproof(
            geom, seed, proof, [0, 1], expected_root=sp.Symbol("other")
        ))
        for bad in (
            replace(proof, opened_cols={**proof.opened_cols, 0: sp.Integer(99)}),
            replace(proof, frontier_hashes={**proof.frontier_hashes, (1, 1): sp.Symbol("changed")}),
        ):
            self.assertFalse(psa.verify_column_multiproof(geom, seed, bad, [0, 1], expected_root=tree.root))

    def test_native_query_order(self) -> None:
        seed, context = sp.symbols("seed context")
        spec = psa.CosetSystemSpec(
            psa.SYM_GEOM, 4, (), {}, (("a", 4, False), ("b", 4, False), ("c", 4, False)),
            (psa.SparseLinearEqOp((((("c", 4, 0, 1),), 6),)),),
            (psa.make_hadamard_r1cs_gate("a", "b", "c", 4),),
        )
        proof = psa.prove_native_coset(
            spec, seed, context, {}, {"a": [sp.Integer(2)], "b": [sp.Integer(3)], "c": [sp.Integer(6)]}
        )
        self.assertTrue(psa.verify_native_coset(spec, seed, context, {}, proof))
        cols = proof.query_cols
        for invalid in (tuple(reversed(cols)), (cols[0], *cols)):
            self.assertFalse(psa.verify_native_coset(
                spec, seed, context, {}, replace(proof, query_cols=invalid), allow_custom_cols=True
            ))

    def test_cap_depth(self) -> None:
        for depth in (1, 8):
            psa.SheafSliceMonoid(depth, {}, sp.Symbol("seed"))
        for depth in (0, 9):
            with self.assertRaises((ValueError, AssertionError)):
                psa.SheafSliceMonoid(depth, {}, sp.Symbol("seed"))

    def test_towers_and_geometries(self) -> None:
        towers = (psa.SYM_TOWER_16_EXT2, psa.CAT1_TOWER_24_EXT5, psa.GOLDILOCKS_TOWER_64_EXT2)
        self.assertEqual(table("tower prime ext_deg base_bytes ext_bytes floor_log2"), [
            [t.name, str(t.prime), str(t.ext_deg), str(t.base_bytes), str(t.ext_bytes),
             str((t.prime ** t.ext_deg).bit_length() - 1)] for t in towers
        ])
        geometries = (psa.SYM_GEOM, psa.CAT1_FAST_GEOM, psa.CAT1_KEM_PROD_GEOM, psa.GOLDILOCKS_POR_PROD_GEOM)
        self.assertEqual(table(
            "geometry col_depth n_cols omega c_shift max_coset_n mask_deg queries_t d_max grind_bits"
        ), [
            [g.name, str(g.col_depth), str(g.n_cols), str(g.omega), str(g.c_shift),
             str(g.max_coset_n), str(g.mask_deg), str(g.queries_t), str(g.d_max), str(g.grind_bits)]
            for g in geometries
        ])

    def test_shifted_cosets(self) -> None:
        geom = psa.SYM_GEOM
        points = geom.coset_points(4)
        self.assertIn(f"SYM_GEOM.coset_points(4) = {points}", DOC.read_text(encoding="utf-8"))
        p = geom.tower.prime
        for k in range(9):
            self.assertEqual(sum(pow(x, k, p) for x in points) % p,
                             4 * pow(geom.c_shift, k, p) % p if k % 4 == 0 else 0)
        kem = psa.CAT1_KEM_PROD_GEOM
        for small, large in ((16, 64), (64, 1024)):
            _, remainder = psa.poly_divmod_monic_int(
                tuple(sp.Integer(c) for c in kem.z_coset_poly(large)),
                kem.z_coset_poly(small), kem.tower.prime,
            )
            self.assertEqual(remainder, (sp.Integer(0),))

    def test_wire_components(self) -> None:
        rows = table(
            "nodes avg_col_frontier_hashes g_sum_bytes q_lde_bytes node_mps_bytes "
            "wit_mp_bytes fs_and_nonce_bytes total_bytes"
        )
        self.assertEqual([(int(r[0]), int(r[1])) for r in rows], [(1, 495), (1, 546), (3, 495), (3, 546)])
        for row in rows:
            n, hashes, g, q, nodes, witness, fs, total = map(int, row)
            ids = tuple(f"node_{i}" for i in range(n))
            spec = psa.CosetSystemSpec(
                psa.GOLDILOCKS_POR_PROD_GEOM, 64, ids, dict.fromkeys(ids, 64),
                tuple((f"bits_{i}", 64, True) for i in range(n)),
                tuple(psa.LimbCarryRangeOp(node, 64, f"bits_{i}", 64, num_limbs=1, limb_bits=64)
                      for i, node in enumerate(ids)),
            )
            self.assertEqual(psa.native_coset_wire_bytes(spec, avg_col_frontier_hashes=hashes), {
                "ct_bytes": 0, "g_sum_bytes": g, "q_lde_bytes": q, "node_mps_bytes": nodes,
                "wit_mp_bytes": witness, "proof_bytes": total, "total_bytes": total,
            })
            self.assertEqual(total - (g + q + nodes + witness), fs)
            self.assertEqual(fs, 36)
