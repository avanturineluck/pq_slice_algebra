# Sparse slices in Lean 4

With `leanprover/lean4:v4.33.1` installed, build offline from the repository root with `cd lean && lake build`. The library uses only Lean's `Init`. Lake builds the examples with the proofs and disables automatic implicit parameters.

## Correspondence with the symbolic reference

- `leaf_interval` gives each coordinate a half-open interval. The adjacent endpoint test in `is_canonical_dfs_prefix_free` separates every earlier interval from every later one, so coordinates cannot repeat. The examples accept the six mixed-height terminals of Act III and reject a leaf inside its predecessor. Natural numbers abstract away machine index limits.
- `fxmss_climb` orders children by parity. Starting with a dense subtree and its honest siblings gives the dense ancestor after any number of merges. The UXMSS(2) examples translate heights down by 253 and check path lengths one, two and two. The model uses a common merge and evaluates the starting subtree densely. The Python key at height 254 is an independent terminal.
- `climb_slice` combines openings and frontier values. The Lean fold stops at supplied coordinates and descends through missing internal nodes. Each supplied value must equal dense evaluation there, and each uncovered in-range leaf (one with no supplied ancestor) must equal the empty value. For a merge preserving two empty inputs, an entirely empty interval evaluates to empty at every height.
- `build_column_tree` supplies the dense model for `verify_column_multiproof`. With queried columns at height zero and honest frontier subtrees, comparing the fold to a caller's root is equivalent to comparing dense evaluation to that root. The theorem applies to any valid boundary. Frontier validation, query normalization and rejection behavior remain separate obligations.

The parent interval contains each child interval. A valid coordinate reaches the root after the difference between the tree depth and its height. Any two dyadic intervals are disjoint or nested because each larger interval is a union of aligned smaller intervals.

## Framing and sparse weights

- SHA-256 padding needs at least nine bytes. One uncached block holds up to 55 input bytes. With a cached 64-byte prefix, lengths from 64 through 119 need one more block. The 598-byte T₊ frame stays at nine online blocks through 33 extra bytes and reaches ten at byte 34. A valid `ChannelSpec` uses at most 32 payload bytes.
- For a homomorphic `FiberMonoid`, projecting a densely evaluated subtree agrees with evaluating projected leaves when projection preserves zero and addition and both digest functions agree on corresponding children. The empty pair collapses as in `merge_slice_nodes`. An active node carrying zero retains its digest and presence.
- Each subtree carries the sum of its leaf weights over its half-open interval. A valid boundary therefore reconstructs the full channel sum. The depth-two example combines weights 0 and 5 with a supplied subtree of weight 7 covering one weighted leaf and one absent sibling. Natural-number addition models a single channel. Fixed-width overflow checks, cryptographic security and RV64IM semantics remain separate obligations.

## Axiom audit

After building, use these commands in a Lean buffer in the package. Each theorem may depend only on `propext`, `Classical.choice` and `Quot.sound`. The proofs use no admissions or custom axioms.

```lean
import PqSliceAlgebra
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
#print axioms PqSliceAlgebra.Slice.parentCoord_contains
#print axioms PqSliceAlgebra.Slice.ancestorCoord_reaches_root
#print axioms PqSliceAlgebra.Slice.dyadic_intervals_disjoint_or_nested
#print axioms PqSliceAlgebra.FiberFraming.uncachedBlocks_single_block_iff
#print axioms PqSliceAlgebra.FiberFraming.onlineBlocksCached_eq_pred_uncached
#print axioms PqSliceAlgebra.FiberFraming.onlineBlocksCached_one_iff
#print axioms PqSliceAlgebra.FiberFraming.tPlus_block9_slack_iff
#print axioms PqSliceAlgebra.FiberFraming.tPlus_byte34_crosses_block10
#print axioms PqSliceAlgebra.FiberFraming.channelSpec_fits_block9_slack
#print axioms PqSliceAlgebra.FiberFraming.active_zero_ne_empty
#print axioms PqSliceAlgebra.FiberFraming.mergeSparseNode_empty_empty
#print axioms PqSliceAlgebra.FiberFraming.project_evalSubtree_hom
#print axioms PqSliceAlgebra.FiberFraming.rangeSum_append
#print axioms PqSliceAlgebra.FiberFraming.evalSubtree_weight_eq_rangeSum
#print axioms PqSliceAlgebra.FiberFraming.reconstruct_conserves_channel_sum
```

Licensed under [MIT-0](../LICENSE).
