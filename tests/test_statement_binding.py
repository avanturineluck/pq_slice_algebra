# SPDX-License-Identifier: MIT-0
"""Check that verifier decisions cover the statement and domain their callers supply."""

from __future__ import annotations

from dataclasses import replace
from typing import Mapping, Optional, Sequence, cast
import unittest

import sympy as sp

import pq_slice_algebra as psa


Coord = tuple[int, int]
Weights = tuple[psa.WeightElem, ...]


class StatementBindingTest(unittest.TestCase):
    """Each refusal stands beside an accepted case, so that a verifier refusing everything fails."""

    def test_coset_geometry_rejects_zero_shift(self) -> None:
        prime = psa.SYM_GEOM.tower.prime
        for shift in (0, prime):
            with self.subTest(shift=shift), self.assertRaisesRegex(AssertionError, "invertible"):
                replace(psa.SYM_GEOM, c_shift=shift)
        geom = replace(psa.SYM_GEOM, c_shift=3)
        slots = set(geom.coset_points(geom.max_coset_n))
        self.assertEqual(len(slots), geom.max_coset_n)
        self.assertTrue(slots.isdisjoint(geom.omega_dom))

    def _spend(self, policy: psa.TreeNode) -> psa.SliceVerifyResult:
        # Depth two: the policy subtree sits at (1, 0) and one zero-weight key signs at (0, 2).
        spec = psa.quorum_vote_spec(1)
        fiber = psa.TransparentChannelFiberMonoid(spec)
        pk_seed, key, nonce, message = sp.symbols("pk_seed sk_crown R_crown M")
        zero: Weights = (0,)

        leaf = psa.active_node(psa.T_sf(pk_seed, 0, 2, psa.WotsTips_fn(key), sp.Tuple(0)), zero)
        right = psa.monoid_merge(spec, 1, 1, leaf, psa.empty_node(spec), pk_seed)
        root = psa.monoid_merge(spec, 2, 0, policy, right, pk_seed)
        pk = psa.make_channel_pk(
            pk_seed, psa.ZERO_16, root.digest, cast(tuple[int, ...], root.weights), spec
        )
        witness = psa.make_wots_witness(pk, fiber, b"", message, 0, 2, zero, key, nonce)
        frontier: dict[Coord, psa.TreeNode] = {} if policy.is_empty else {(1, 0): policy}
        return psa.verify_transparent_slice(pk, spec, b"", message, [witness], frontier, D_max=2)

    def test_crown_fast_path_rejects_omitted_empty_policy_subtree(self) -> None:
        spec = psa.quorum_vote_spec(1)
        clauses: tuple[psa.Clause, ...] = (({0: 1}, (), 1, 0, ()),)
        omitted = self._spend(psa.empty_node(spec))
        self.assertTrue(omitted.ok)
        self.assertFalse(omitted.crown_fast_path)
        self.assertFalse(psa.evaluate_policy(omitted, clauses))

        # Presence decides, not weight: an occupied policy subtree of weight zero also qualifies.
        occupied: tuple[Weights, ...] = ((2,), (0,))
        for weights in occupied:
            with self.subTest(weights=weights):
                present = self._spend(psa.active_node(sp.Symbol("h_policy"), weights))
                self.assertTrue(present.ok)
                self.assertTrue(present.crown_fast_path)
                self.assertTrue(psa.evaluate_policy(present, clauses))

    def test_verify_native_coset_binds_capability_roots_and_fails_closed(self) -> None:
        pk_seed, context = sp.symbols("pk_seed ctx_cap_binding")
        coord: Coord = (0, 0)
        cap_id = psa.CAP_RANGE
        fiber = psa.CosetCodewordFiber(psa.SYM_GEOM, pk_seed, cap_id, n_slots=4, tag_prefix="cap_binding")
        sheaf = psa.SheafSliceMonoid(cap_depth=2, fibers={cap_id: fiber}, pk_seed=pk_seed)
        opened = fiber.encode_leaf(coord, [sp.Integer(5)])
        other = fiber.encode_leaf((0, 1), [sp.Integer(9)])
        opening = sheaf.open_sheaf(psa.SheafValue({cap_id: opened}, coord), [cap_id])
        sheaf_roots: dict[Coord, sp.Expr] = {coord: opening.code_root}
        bindings: dict[str, tuple[Coord, int]] = {"col_a": (coord, cap_id)}

        # The statement says that col_a holds some four-bit value, so both codewords can satisfy it.
        spec = psa.CosetSystemSpec(
            geom=psa.SYM_GEOM,
            sys_coset_n=4,
            committed_ids=("col_a",),
            committed_coset_ns={"col_a": 4},
            witness_specs=(("bits", 4, True),),
            linear_ops=(psa.LimbCarryRangeOp("col_a", 4, "bits", 4, num_limbs=1, limb_bits=4),),
        )

        def prove(codeword: psa.CosetCodeword, value: int) -> psa.NativeCosetProofWire:
            bits = [sp.Integer((value >> s) & 1) for s in range(4)]
            return psa.prove_native_coset(
                spec, pk_seed, context, {"col_a": codeword}, {"bits": bits},
                cap_openings={coord: opening}, salt="cap_binding",
            )

        def verify(
            proof: psa.NativeCosetProofWire,
            code_root: sp.Expr,
            monoid: Optional[psa.SheafSliceMonoid],
            roots: Optional[Mapping[Coord, sp.Expr]],
            caps: Optional[Mapping[str, tuple[Coord, int]]] = None,
        ) -> bool:
            return psa.verify_native_coset(
                spec, pk_seed, context, {"col_a": code_root}, proof,
                sheaf=monoid, expected_sheaf_roots=roots, expected_cap_bindings=caps, salt="cap_binding",
            )

        proof = prove(opened, 5)
        root = opened.code_root
        self.assertFalse(verify(proof, root, None, None))
        self.assertFalse(psa.verify_native_coset(
            spec, pk_seed, context, {"col_a": root}, proof, salt="cap_binding",
            sheaf=sheaf, expected_sheaf_roots=sheaf_roots, required_bound_ids={"col_a"},
        ))
        self.assertTrue(psa.verify_native_coset(
            spec, pk_seed, context, {"col_a": root}, proof, salt="cap_binding",
            allow_unchecked_cap_openings=True,
        ))
        self.assertFalse(psa.verify_native_coset(
            spec, pk_seed, context, {"col_a": root}, proof, salt="cap_binding",
            sheaf=None, allow_unchecked_cap_openings=True, expected_sheaf_roots=sheaf_roots,
        ))
        self.assertFalse(psa.verify_native_coset(
            spec, pk_seed, context, {"col_a": root}, proof, salt="cap_binding",
            sheaf=None, allow_unchecked_cap_openings=True, expected_cap_bindings=bindings,
        ))
        self.assertFalse(psa.verify_native_coset(
            spec, pk_seed, context, {"col_a": root}, proof, salt="cap_binding",
            sheaf=None, allow_unchecked_cap_openings=True, required_bound_ids={"col_a"},
        ))
        self.assertTrue(verify(proof, root, sheaf, sheaf_roots))
        self.assertFalse(verify(proof, root, sheaf, None))
        self.assertFalse(verify(proof, root, None, sheaf_roots))

        self.assertTrue(verify(proof, root, sheaf, sheaf_roots, bindings))
        self.assertFalse(verify(proof, root, None, None, bindings))
        unresolved: tuple[dict[str, tuple[Coord, int]], ...] = (
            {"col_b": (coord, cap_id)},
            {"col_a": ((0, 1), cap_id)},
            {"col_a": (coord, psa.CAP_POLICY)},
        )
        for caps in unresolved:
            with self.subTest(caps=caps):
                self.assertFalse(verify(proof, root, sheaf, sheaf_roots, caps))

        # A valid proof about another codeword passes beside the same opening until the two are bound.
        other_proof = prove(other, 9)
        self.assertNotEqual(other.code_root, root)
        self.assertTrue(verify(other_proof, other.code_root, sheaf, sheaf_roots))
        self.assertFalse(verify(other_proof, other.code_root, sheaf, sheaf_roots, bindings))

        pair = replace(spec, committed_ids=("col_a", "col_b"), committed_coset_ns={"col_a": 4, "col_b": 4})
        second = (0, 1)
        other_opening = sheaf.open_sheaf(psa.SheafValue({cap_id: other}, second), [cap_id])
        pair_proof = psa.prove_native_coset(
            pair, pk_seed, context, {"col_a": opened, "col_b": other},
            {"bits": [sp.Integer(b) for b in (1, 0, 1, 0)]},
            cap_openings={coord: opening, second: other_opening},
        )

        def covered(ids: set[str], *, require_all: bool = False, complete: bool = False) -> bool:
            supplied = dict(bindings)
            if complete:
                supplied["col_b"] = (second, cap_id)
            return psa.verify_native_coset(
                pair, pk_seed, context, {"col_a": root, "col_b": other.code_root}, pair_proof,
                sheaf=sheaf, expected_sheaf_roots={coord: opening.code_root, second: other_opening.code_root},
                expected_cap_bindings=supplied, required_bound_ids=ids, require_all_committed_bound=require_all,
            )

        self.assertTrue(covered({"col_a"}))
        self.assertFalse(covered({"col_b"}))
        self.assertFalse(covered(set(), require_all=True))
        self.assertTrue(covered(set(), require_all=True, complete=True))
        self.assertFalse(covered({"unknown"}, require_all=True, complete=True))

    def test_worked_column_opening_from_request_to_external_root(self) -> None:
        seed, ctx = sp.symbols("seed ctx")
        base = psa.SYM_GEOM
        geom = replace(base, n_cols=8, col_depth=3, omega=pow(base.omega, 4, base.tower.prime),
                       max_coset_n=2, mask_deg=2, queries_t=1)
        tree = psa.build_column_tree(geom, seed, sp.Symbol("tag"), 0, tuple(map(sp.Integer, range(8))))
        request = [5, 1, 5]
        mp = psa.open_column_multiproof(tree, request)
        self.assertEqual(list(mp.opened_cols), [1, 5])
        self.assertEqual(set(mp.frontier_hashes), {(0, 0), (0, 4), (1, 1), (1, 3)})
        self.assertTrue(psa.verify_column_multiproof(geom, seed, mp, request, expected_root=tree.root))
        self.assertFalse(psa.verify_column_multiproof(geom, seed, mp, request, expected_root=psa.BOT_H))
        for cols in ([1], [1, 2, 5]):
            bad = psa.open_column_multiproof(tree, cols)
            self.assertFalse(psa.verify_column_multiproof(geom, seed, bad, request, expected_root=tree.root))

        spec = psa.CosetSystemSpec(base, 4, (), {}, (("bits", 4, True),), ())
        proof = psa.prove_native_coset(
            spec, seed, ctx, {}, {"bits": [sp.Integer(0)] * 4}, override_query_cols=request
        )
        self.assertEqual(proof.query_cols, (1, 5))
        self.assertTrue(psa.verify_native_coset(spec, seed, ctx, {}, proof, allow_custom_cols=True))
        for order in ((5, 1), (1, 1, 5)):
            self.assertFalse(psa.verify_native_coset(
                spec, seed, ctx, {}, replace(proof, query_cols=order), allow_custom_cols=True
            ))

    def test_worked_present_zero_survives_reconstruction_and_sheaf_projection(self) -> None:
        channel = psa.quorum_vote_spec(1)
        clause: psa.Clause = ({0: 1}, (), 1, 0, ())
        empty = psa.empty_node(channel)
        active = psa.active_node(sp.Symbol("policy"), (0,))
        self.assertTrue(empty.is_absent)
        self.assertFalse(active.is_absent)
        self.assertFalse(psa.evaluate_policy(self._spend(empty), [clause]))
        self.assertTrue(psa.evaluate_policy(self._spend(active), [clause]))

        seed, ctx = sp.symbols("seed ctx")
        cap = psa.CAP_RANGE
        fiber = psa.CosetCodewordFiber(psa.SYM_GEOM, seed, cap, 4)
        policy_fiber = psa.CosetCodewordFiber(psa.SYM_GEOM, seed, psa.CAP_POLICY, 4)
        sheaf = psa.SheafSliceMonoid(2, {cap: fiber, psa.CAP_POLICY: policy_fiber}, seed)
        absent_cases = (psa.SheafValue({}, (0, 0)), psa.SheafValue({cap: None}, (0, 0)), sheaf.zero)
        for value in absent_cases:
            self.assertTrue(sheaf.is_zero(value))
            self.assertEqual(sheaf.project_wire(value), psa.BOT_H)
            with self.assertRaises(ValueError):
                sheaf.open_sheaf(value, [cap])

        leaf = fiber.encode_leaf((0, 0), [sp.Integer(0)] * 4)
        self.assertTrue(fiber.zero.is_absent)
        self.assertFalse(leaf.is_absent)
        self.assertNotEqual(leaf.code_root, psa.BOT_H)
        coord = (1, 0)
        merged = fiber.merge_fiber(leaf, fiber.zero, *coord)
        present = psa.SheafValue({cap: leaf}, (0, 0))
        missing = psa.SheafValue({cap: None}, (0, 1))
        self.assertEqual(sheaf.merge_fiber(present, missing, *coord).branches[cap], merged)
        self.assertFalse(merged.is_absent)
        state = psa.SheafValue({cap: merged, psa.CAP_POLICY: None}, coord)
        root = sheaf.project_wire(state)
        self.assertNotEqual(root, psa.BOT_H)
        opening = sheaf.open_sheaf(state, [cap])
        self.assertEqual(opening.opened_cap_roots, {cap: merged.code_root})
        self.assertTrue(sheaf.verify_sheaf_opening(opening))
        with self.assertRaises(ValueError):
            sheaf.open_sheaf(state, [psa.CAP_POLICY])

        spec = psa.CosetSystemSpec(
            psa.SYM_GEOM, 4, ("zero",), {"zero": 4}, (), (),
            custom_quad_gates=(psa.make_boolean_gate("zero", 4),),
        )
        proof = psa.prove_native_coset(spec, seed, ctx, {"zero": merged}, {}, cap_openings={coord: opening})
        self.assertTrue(psa.verify_native_coset(
            spec, seed, ctx, {"zero": merged.code_root}, proof, sheaf=sheaf,
            expected_sheaf_roots={coord: root}, expected_cap_bindings={"zero": (coord, cap)},
            require_all_committed_bound=True,
        ))

    def test_cca_guarded_partial_decapsulate_binds_ciphertext_to_spec(self) -> None:
        pk_seed, context = sp.symbols("pk_seed ctx_ct_binding")
        profile = replace(psa.SYM_MLWE_2X2_PROFILE, name="SYM_RLWE_1X1_N4", k_mod=1, max_parties=1)
        prime, n = profile.prime, profile.n_sub
        fiber = psa.CosetCodewordFiber(profile.geom, pk_seed, psa.CAP_KEM, n_slots=n, tag_prefix="ct_binding")
        a_mat = psa.expand_a_matrix(pk_seed, profile)
        zeros = [sp.Integer(0)] * n
        secret = [[sp.Integer(b) for b in (1, 0, 1, 1)]]
        p_a, _ = psa.mlwe_keygen_share(profile, fiber, (0, 0), a_mat, secret, [zeros])

        error, error_msg = (-2, 1, 0, -1), (-1, 0, 1, -2)
        error_planes = psa.twos_comp_decompose_vec(error, 2)
        error_msg_planes = psa.twos_comp_decompose_vec(error_msg, 2)
        message = (1, 0, 1, 1)

        def encapsulate(ephemeral: Sequence[int], bits: Sequence[int]) -> psa.ModuleLweCiphertext:
            return psa.mlwe_encapsulate(
                profile, a_mat, p_a,
                [[sp.Integer(b) for b in ephemeral]],
                [[sp.Integer(e % prime) for e in error]],
                [sp.Integer(e % prime) for e in error_msg],
                [sp.Integer(b) for b in bits],
            )

        ct_1 = encapsulate((1, 1, 0, 1), message)
        ct_2 = encapsulate((0, 1, 1, 0), (0, 1, 1, 0))
        encap_op = psa.ModuleLweEncapOp(
            n_sub=n, k_mod=1, err_bits=2, q_half=profile.q_half, a_mat=a_mat, p_A_vec=p_a, ct=ct_1,
            s_plane_ids=("sB",), eb_plane_ids=(("eB_0", "eB_1"),), ebp_plane_ids=("eBp_0", "eBp_1"),
            k_msg_plane_id="k_msg", coset_n=n,
        )
        witness: dict[str, Sequence[psa.BaseElem]] = {
            "sB": [sp.Integer(b) for b in (1, 1, 0, 1)],
            "eB_0": error_planes[0],
            "eB_1": error_planes[1],
            "eBp_0": error_msg_planes[0],
            "eBp_1": error_msg_planes[1],
            "k_msg": [sp.Integer(b) for b in message],
        }
        spec = psa.CosetSystemSpec(
            geom=profile.geom,
            sys_coset_n=n,
            committed_ids=(),
            committed_coset_ns={},
            witness_specs=tuple((name, n, True) for name in witness),
            linear_ops=(encap_op,),
        )

        def prove(statement: psa.CosetSystemSpec) -> psa.NativeCosetProofWire:
            return psa.prove_native_coset(statement, pk_seed, context, {}, witness, salt="ct_binding")

        def decapsulate(
            statement: psa.CosetSystemSpec, ct: psa.ModuleLweCiphertext, proof: psa.NativeCosetProofWire
        ) -> Optional[psa.PartialDecShare]:
            return psa.cca_guarded_mlwe_partial_decapsulate(
                profile, statement, 0, pk_seed, context, {}, ct, proof, secret, zeros, salt="ct_binding"
            )

        proof = prove(spec)
        stray = psa.CapabilitySliceOpening(sp.Symbol("stray"), {}, {})
        self.assertIsNone(decapsulate(spec, ct_1, replace(proof, cap_openings={(0, 0): stray})))
        share = decapsulate(spec, ct_1, proof)
        if share is None:
            self.fail("the guard refused the ciphertext named by its own statement")
        self.assertEqual(psa.combine_mlwe_threshold_decapsulation(profile, ct_1, [share]), message)

        # The second case changes u_B alone, which the partial share itself never reads.
        for ct in (ct_2, replace(ct_1, u_B=ct_2.u_B)):
            with self.subTest(ct=ct):
                self.assertNotEqual(ct, ct_1)
                self.assertIsNone(decapsulate(spec, ct, proof))

        # Without an encapsulation relation the proof still verifies, but it says nothing about ct_1.
        bare_spec = replace(spec, linear_ops=())
        bare_proof = prove(bare_spec)
        self.assertTrue(
            psa.verify_native_coset(bare_spec, pk_seed, context, {}, bare_proof, salt="ct_binding")
        )
        self.assertIsNone(decapsulate(bare_spec, ct_1, bare_proof))


if __name__ == "__main__":
    unittest.main()
