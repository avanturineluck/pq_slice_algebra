# Sparse slices in Lean 4

With `leanprover/lean4:v4.33.1` installed, build offline from the repository root with `cd lean && lake build`. The library uses only Lean's `Init`. Lake builds the examples with the proofs and disables automatic implicit parameters.

## Correspondence with the symbolic reference

- `leaf_interval` gives each coordinate a half-open interval. The adjacent endpoint test in `is_canonical_dfs_prefix_free` separates every earlier interval from every later one, so coordinates cannot repeat. The examples accept the six mixed-height terminals of Act III and reject a leaf inside its predecessor. Natural numbers abstract away machine index limits.
- `fxmss_climb` orders children by parity. Starting with a dense subtree and its honest siblings gives the dense ancestor after any number of merges. The UXMSS(2) examples translate heights down by 253 and check path lengths one, two and two. The model uses a common merge and evaluates the starting subtree densely. The Python key at height 254 is an independent terminal.
- `climb_slice` combines openings and frontier values. The Lean fold stops at supplied coordinates and descends through missing internal nodes. Each supplied value must equal dense evaluation there, and each uncovered in-range leaf (one with no supplied ancestor) must equal the empty value. For a merge preserving two empty inputs, an entirely empty interval evaluates to empty at every height.
- `build_column_tree` supplies the dense model for `verify_column_multiproof`. With queried columns at height zero and honest frontier subtrees, comparing the fold to a caller's root is equivalent to comparing dense evaluation to that root. The theorem applies to any valid boundary. Frontier validation, query normalization and rejection behavior remain separate obligations.

The proofs cover structural evaluation. Cryptographic security reductions, SHA-256 framing and RV64IM semantics remain outside their scope.

## Axiom audit

After building, use these commands in a Lean buffer in the package. Each theorem may depend only on `propext`, `Classical.choice` and `Quot.sound`. The proofs use no admissions or custom axioms.

```lean
import PqSliceAlgebra.Slice
#print axioms PqSliceAlgebra.Slice.leafInterval_width
#print axioms PqSliceAlgebra.Slice.leafEnd_le_two_pow
#print axioms PqSliceAlgebra.Slice.parent_interval_partition
#print axioms PqSliceAlgebra.Slice.strictlyOrdered_pairwise_disjoint
#print axioms PqSliceAlgebra.Slice.canonicalCut_nodup
#print axioms PqSliceAlgebra.Slice.fxmssClimb_authPath_eq_evalSubtree
#print axioms PqSliceAlgebra.Slice.fxmssClimb_reaches_root
#print axioms PqSliceAlgebra.Slice.reconstructFromBoundary_eq_evalSubtree
#print axioms PqSliceAlgebra.Slice.reconstructFromBoundary_root_eq
#print axioms PqSliceAlgebra.Slice.evalSubtree_all_empty
#print axioms PqSliceAlgebra.Slice.columnMultiproof_binds_external_root
```

Licensed under [MIT-0](../LICENSE).
