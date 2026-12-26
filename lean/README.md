# Sparse slices in Lean 4

With `leanprover/lean4:v4.33.1` installed, build offline from the repository root with `cd lean && lake build`. The library uses only Lean's `Init`. Lake builds the examples with the proofs and disables automatic implicit parameters.

## Correspondence with the symbolic reference

- `leaf_interval` gives each coordinate a half-open interval. The adjacent endpoint test in `is_canonical_dfs_prefix_free` separates every earlier interval from every later one, so coordinates cannot repeat. The examples accept the six mixed-height terminals of Act III and reject a leaf inside its predecessor. Natural numbers abstract away machine index limits.
- `fxmss_climb` orders children by parity. Starting with a dense subtree and its honest siblings gives the dense ancestor after any number of merges. The UXMSS(2) examples translate heights down by 253 and check path lengths one, two and two. The model uses a common merge and evaluates the starting subtree densely. The Python key at height 254 is an independent terminal.
- `climb_slice` combines openings and frontier values. The Lean fold stops at supplied coordinates and descends through missing internal nodes. Each supplied value must equal dense evaluation there, and each uncovered in-range leaf (one with no supplied ancestor) must equal the empty value. For a merge preserving two empty inputs, an entirely empty interval evaluates to empty at every height.
- `build_column_tree` supplies the dense model for `verify_column_multiproof`. With queried columns at height zero and honest frontier subtrees, comparing the fold to a caller's root is equivalent to comparing dense evaluation to that root. The theorem applies to any valid boundary. Frontier validation, query normalization and rejection behavior remain separate obligations.

The parent interval contains each child interval. A valid coordinate reaches the root after the difference between the tree depth and its height. Any two dyadic intervals are disjoint or nested because each larger interval is a union of aligned smaller intervals.

A singleton authentication boundary gives the same root as climbing with the supplied siblings, even for arbitrary sibling values. The cut traversal descends from the root and stops at selected terminals. The frontier contains the first off-spine children of expanded parents. A selected parent ends traversal, so its children are excluded. For a nonempty canonical cut, each admissible coordinate belongs to exactly one of the spine, frontier and hidden regions. Distinct frontier intervals are disjoint. With `s` terminals, `p` spine coordinates and `f` frontier coordinates, the traversal gives duplicate-free lists and `2s + f = p + 1`. The depth-three example has three terminals, eight spine coordinates and three frontier coordinates.

## Framing and sparse weights

- SHA-256 padding needs at least nine bytes. One uncached block holds up to 55 input bytes. With a cached 64-byte prefix, lengths from 64 through 119 need one more block. The 598-byte T₊ frame stays at nine online blocks through 33 extra bytes and reaches ten at byte 34. A valid `ChannelSpec` uses at most 32 payload bytes.
- For a homomorphic `FiberMonoid`, projecting a densely evaluated subtree agrees with evaluating projected leaves when projection preserves zero and addition and both digest functions agree on corresponding children. The empty pair collapses as in `merge_slice_nodes`. An active node carrying zero retains its digest and presence.
- Each subtree carries the sum of its leaf weights over its half-open interval. A valid boundary therefore reconstructs the full channel sum. The depth-two example combines weights 0 and 5 with a supplied subtree of weight 7 covering one weighted leaf and one absent sibling. Natural-number addition models a single channel. Cryptographic security and RV64IM semantics remain separate obligations.

Checked addition rejects sums above the channel bound. Both groupings succeed when the three-input total fits. The recursive evaluator checks each leaf and each merge. Nonnegative weights make success equivalent to the full interval sum fitting the bound.

## Integer encoding

A signed two’s-complement slot holds `w` unsigned 64-bit limbs, least significant first, with little-endian bytes within each limb. The encoder rejects zero width and values outside the signed range. Decoding the resulting limbs recovers every in-range input.

For positive bit width `b`, an odd modulus above `2^b` recovers the full signed range by centered lifting. Every positive modulus at most `2^b` loses the negative endpoint. At four bits, lifting −8 gives −8 modulo 17, +8 modulo 16 and +5 modulo 13. The midpoint tie stays positive.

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
#print axioms PqSliceAlgebra.Slice.reconstructFromBoundary_singletonAuth_eq_fxmssClimb
#print axioms PqSliceAlgebra.Slice.cut_partition_trichotomy
#print axioms PqSliceAlgebra.Slice.frontier_antichain_disjoint
#print axioms PqSliceAlgebra.Slice.cut_frontier_count_identity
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
#print axioms PqSliceAlgebra.FiberFraming.checkedAdd_assoc_of_sum_le
#print axioms PqSliceAlgebra.FiberFraming.checkedEvalSubtree_eq_some_of_rangeSum_le
#print axioms PqSliceAlgebra.IntegerEncoding.decodeSignedLimbs64_encodeSignedLimbs64
#print axioms PqSliceAlgebra.IntegerEncoding.encodeSignedLimbs64_none_of_out_of_range
#print axioms PqSliceAlgebra.IntegerEncoding.centerLiftMod_recovers_signed_range
#print axioms PqSliceAlgebra.IntegerEncoding.centerLiftMod_neg_endpoint_fails_of_le
```

Licensed under [MIT-0](../LICENSE).
