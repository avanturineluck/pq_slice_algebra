-- SPDX-License-Identifier: MIT-0
import Init
import PqSliceAlgebra.Slice

set_option autoImplicit false

namespace PqSliceAlgebra.FiberFraming

def ceilDiv64 (n : Nat) : Nat := (n + 63) / 64

def uncachedBlocks (totalLen : Nat) : Nat := ceilDiv64 (totalLen + 9)

def onlineBlocksCached (totalLen : Nat) : Nat :=
  if totalLen ≤ 55 then 0 else ceilDiv64 (totalLen - 55)

theorem uncachedBlocks_single_block_iff (L : Nat) : uncachedBlocks L = 1 ↔ L ≤ 55 := by
  unfold uncachedBlocks ceilDiv64
  omega

theorem onlineBlocksCached_eq_pred_uncached {L : Nat} (h : 64 ≤ L) :
    onlineBlocksCached L + 1 = uncachedBlocks L := by
  unfold onlineBlocksCached uncachedBlocks
  rw [if_neg (by omega)]
  unfold ceilDiv64
  omega

theorem onlineBlocksCached_one_iff {L : Nat} (h : 64 ≤ L) :
    onlineBlocksCached L = 1 ↔ L ≤ 119 := by
  have count := onlineBlocksCached_eq_pred_uncached h
  unfold uncachedBlocks ceilDiv64 at count
  omega

theorem tPlus_block9_slack_iff (bV : Nat) :
    onlineBlocksCached (598 + bV) = 9 ↔ bV ≤ 33 := by
  unfold onlineBlocksCached
  rw [if_neg (by omega)]
  unfold ceilDiv64
  omega

theorem tPlus_byte34_crosses_block10 : onlineBlocksCached (598 + 34) = 10 := by decide

structure ChannelSpec where
  arity : Nat
  widthBytes : Nat
  digestBytes : Nat
  deriving DecidableEq, Repr

def ChannelSpec.Valid (s : ChannelSpec) : Prop :=
  (s.digestBytes = 16 ∨ s.digestBytes = 32) ∧
  ((s.arity = 0 ∧ s.widthBytes = 0) ∨
    (1 ≤ s.arity ∧ (s.widthBytes = 2 ∨ s.widthBytes = 8) ∧ s.arity * s.widthBytes ≤ 32))

theorem channelSpec_fits_block9_slack {s : ChannelSpec} (hv : s.Valid) :
    onlineBlocksCached (598 + s.arity * s.widthBytes) = 9 := by
  apply (tPlus_block9_slack_iff _).mpr
  rcases hv.2 with baseline | channels
  · simp [baseline.1]
  · exact Nat.le_trans channels.2.2 (by decide)

universe u v w
variable {D : Type u} {V : Type v} {W : Type w}

inductive SparseNode (D : Type u) (W : Type w) where
  | empty
  | active (digest : D) (wire : W)
  deriving DecidableEq, Repr

def SparseNode.wireOr (zero : W) : SparseNode D W → W
  | .empty => zero
  | .active _ value => value

def SparseNode.mapWire (f : V → W) : SparseNode D V → SparseNode D W
  | .empty => .empty
  | .active d value => .active d (f value)

theorem active_zero_ne_empty (d : D) (zeroW : W) :
    SparseNode.active d zeroW ≠ SparseNode.empty := by
  intro h
  cases h

def mergeSparseNode (zeroW : W) (addW : W → W → W)
    (hashMerge : Nat → Nat → SparseNode D W → SparseNode D W → D) (lvl idx : Nat) :
    SparseNode D W → SparseNode D W → SparseNode D W
  | .empty, .empty => .empty
  | l, r => .active (hashMerge lvl idx l r) (addW (l.wireOr zeroW) (r.wireOr zeroW))

theorem mergeSparseNode_empty_empty (zeroW : W) (addW : W → W → W)
    (hashMerge : Nat → Nat → SparseNode D W → SparseNode D W → D) (lvl idx : Nat) :
    mergeSparseNode zeroW addW hashMerge lvl idx .empty .empty = .empty := rfl

theorem project_evalSubtree_hom (project : V → W) (zeroV : V) (zeroW : W)
    (addV : V → V → V) (addW : W → W → W)
    (hashV : Nat → Nat → SparseNode D V → SparseNode D V → D)
    (hashW : Nat → Nat → SparseNode D W → SparseNode D W → D)
    (hzero : project zeroV = zeroW)
    (hadd : ∀ a b, project (addV a b) = addW (project a) (project b))
    (hhash : ∀ lvl idx l r, hashV lvl idx l r = hashW lvl idx (l.mapWire project) (r.mapWire project))
    (leaves : Nat → SparseNode D V) (k idx : Nat) :
    (Slice.evalSubtree leaves (mergeSparseNode zeroV addV hashV) k idx).mapWire project =
      Slice.evalSubtree (fun i => (leaves i).mapWire project) (mergeSparseNode zeroW addW hashW) k idx := by
  have commute (lvl i : Nat) (l r : SparseNode D V) :
      (mergeSparseNode zeroV addV hashV lvl i l r).mapWire project =
        mergeSparseNode zeroW addW hashW lvl i (l.mapWire project) (r.mapWire project) := by
    cases l <;> cases r <;>
      simp only [mergeSparseNode, SparseNode.mapWire, SparseNode.wireOr, hadd, hzero, hhash]
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    rw [Slice.evalSubtree, Slice.evalSubtree, commute, ih, ih]

def rangeSum (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | start, len + 1 => f start + rangeSum f (start + 1) len

theorem rangeSum_append (f : Nat → Nat) (start a b : Nat) :
    rangeSum f start (a + b) = rangeSum f start a + rangeSum f (start + a) b := by
  induction a generalizing start with
  | zero => simp [rangeSum]
  | succ a ih =>
    rw [Nat.succ_add, rangeSum, ih, rangeSum, Nat.add_assoc (f start),
      show start + 1 + a = start + (a + 1) by omega]

variable (leaves : Nat → SparseNode D Nat)
    (hashMerge : Nat → Nat → SparseNode D Nat → SparseNode D Nat → D)

theorem evalSubtree_weight_eq_rangeSum (k idx : Nat) :
    (Slice.evalSubtree leaves (mergeSparseNode 0 (· + ·) hashMerge) k idx).wireOr 0 =
      rangeSum (fun j => (leaves j).wireOr 0) (Slice.leafStart ⟨k, idx⟩) (2 ^ k) := by
  have weight (lvl i : Nat) (l r : SparseNode D Nat) :
      (mergeSparseNode 0 (· + ·) hashMerge lvl i l r).wireOr 0 = l.wireOr 0 + r.wireOr 0 := by
    cases l <;> cases r <;> rfl
  induction k generalizing idx with
  | zero => simp [Slice.evalSubtree, Slice.leafStart, rangeSum]
  | succ k ih =>
    rw [Slice.evalSubtree, weight, ih, ih]
    have start : Slice.leafStart ⟨k + 1, idx⟩ = Slice.leafStart ⟨k, 2 * idx⟩ := by
      change idx * 2 ^ (k + 1) = 2 * idx * 2 ^ k
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm idx 2]
    have mid : Slice.leafStart ⟨k, 2 * idx + 1⟩ = Slice.leafStart ⟨k, 2 * idx⟩ + 2 ^ k := by
      simp [Slice.leafStart, Nat.add_mul]
    rw [start, mid, Nat.pow_succ, Nat.mul_two, rangeSum_append]

theorem reconstruct_conserves_channel_sum {boundary : Slice.Coord → Option (SparseNode D Nat)}
    {depth : Nat}
    (hb : Slice.ValidBoundary leaves .empty (mergeSparseNode 0 (· + ·) hashMerge) boundary depth) :
    (Slice.reconstructFromBoundary .empty (mergeSparseNode 0 (· + ·) hashMerge) boundary depth 0).wireOr 0 =
      rangeSum (fun j => (leaves j).wireOr 0) 0 (2 ^ depth) := by
  rw [Slice.reconstructFromBoundary_root_eq leaves _ .empty boundary hb,
    evalSubtree_weight_eq_rangeSum]
  simp [Slice.leafStart]

example :
    let data : Nat → SparseNode Nat Nat := fun
      | 0 => .active 10 0
      | 1 => .active 11 5
      | 2 => .active 12 7
      | _ => .empty
    let digest : Nat → Nat → SparseNode Nat Nat → SparseNode Nat Nat → Nat := fun _ _ _ _ => 20
    let supplied : Slice.Coord → Option (SparseNode Nat Nat) := fun c =>
      if c = ⟨0, 0⟩ ∨ c = ⟨0, 1⟩ then some (data c.index)
      else if c = ⟨1, 1⟩ then some (.active 20 7) else none
    data 0 ≠ .empty ∧
      (Slice.reconstructFromBoundary .empty (mergeSparseNode 0 (· + ·) digest) supplied 2 0).wireOr 0 = 12 := by
  intro data digest supplied
  have valid : Slice.ValidBoundary data .empty (mergeSparseNode 0 (· + ·) digest) supplied 2 := by
    constructor
    · intro c v e
      unfold supplied at e
      split at e
      · rename_i present
        cases e
        rcases present with rfl | rfl <;> rfl
      · split at e
        · rename_i right
          subst c
          cases e
          rfl
        · contradiction
    · intro i bound absent
      have leaf := absent 0 (by decide)
      have parent := absent 1 (by decide)
      change i < 4 at bound
      have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases pos with rfl | rfl | rfl | rfl
      · change some (data 0) = none at leaf
        contradiction
      · change some (data 1) = none at leaf
        contradiction
      · change some (SparseNode.active (20 : Nat) (7 : Nat)) = none at parent
        contradiction
      · rfl
  exact ⟨active_zero_ne_empty 10 0, (reconstruct_conserves_channel_sum data digest valid).trans rfl⟩


def checkedAdd (bound a b : Nat) : Option Nat :=
  if a + b ≤ bound then some (a + b) else none

theorem checkedAdd_assoc_of_sum_le (bound a b c : Nat) :
    (a + b + c ≤ bound →
      (checkedAdd bound a b).bind (checkedAdd bound · c) = some (a + b + c) ∧
      (checkedAdd bound b c).bind (checkedAdd bound a ·) = some (a + b + c)) ∧
    (bound < a + b → checkedAdd bound a b = none) := by
  constructor
  · intro h
    have hab : a + b ≤ bound := by omega
    have hbc : b + c ≤ bound := by omega
    have hall : a + (b + c) ≤ bound := by omega
    simp [checkedAdd, hab, hbc, hall, Nat.add_assoc]
  · intro h
    unfold checkedAdd
    exact if_neg (by omega : ¬ a + b ≤ bound)

def checkedEvalWeight {D : Type u} (bound : Nat) (data : Nat → SparseNode D Nat) :
    Nat → Nat → Option Nat
  | 0, i =>
    let w := (data i).wireOr 0
    if w ≤ bound then some w else none
  | k + 1, i => do
    let a ← checkedEvalWeight bound data k (2 * i)
    let b ← checkedEvalWeight bound data k (2 * i + 1)
    checkedAdd bound a b

private theorem checkedSum (bound : Nat) (data : Nat → SparseNode D Nat) (k idx : Nat) :
    checkedEvalWeight bound data k idx =
      let s := rangeSum (fun j => (data j).wireOr 0) (Slice.leafStart ⟨k, idx⟩) (2 ^ k)
      if s ≤ bound then some s else none := by
  induction k generalizing idx with
  | zero => simp [checkedEvalWeight, rangeSum, Slice.leafStart]
  | succ k ih =>
    have start : Slice.leafStart ⟨k + 1, idx⟩ = Slice.leafStart ⟨k, 2 * idx⟩ := by
      change idx * 2 ^ (k + 1) = 2 * idx * 2 ^ k
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.mul_assoc, Nat.mul_comm idx 2]
    have mid : Slice.leafStart ⟨k, 2 * idx + 1⟩ = Slice.leafStart ⟨k, 2 * idx⟩ + 2 ^ k := by
      simp [Slice.leafStart, Nat.add_mul]
    have combine (a b : Nat) :
        (if a ≤ bound then some a else none).bind (fun x =>
          (if b ≤ bound then some b else none).bind (fun y => checkedAdd bound x y)) =
          (if a + b ≤ bound then some (a + b) else none) := by
      by_cases ha : a ≤ bound
      · by_cases hb : b ≤ bound
        · simp [ha, hb, checkedAdd]
        · simp [ha, hb, show ¬ a + b ≤ bound by omega]
      · simp [ha, show ¬ a + b ≤ bound by omega]
    simp only [checkedEvalWeight, ih, start, mid, Nat.pow_succ, Nat.mul_two, rangeSum_append]
    exact combine _ _

theorem checkedEvalSubtree_eq_some_of_rangeSum_le (bound : Nat)
    (data : Nat → SparseNode D Nat) (k idx : Nat) :
    checkedEvalWeight bound data k idx =
      some (rangeSum (fun j => (data j).wireOr 0) (Slice.leafStart ⟨k, idx⟩) (2 ^ k)) ↔
    rangeSum (fun j => (data j).wireOr 0) (Slice.leafStart ⟨k, idx⟩) (2 ^ k) ≤ bound := by
  rw [checkedSum]
  dsimp only
  split <;> simp_all

end PqSliceAlgebra.FiberFraming
