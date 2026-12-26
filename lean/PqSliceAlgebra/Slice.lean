-- SPDX-License-Identifier: MIT-0
import Init

set_option autoImplicit false

namespace PqSliceAlgebra.Slice

structure Coord where
  height : Nat
  index : Nat
  deriving DecidableEq, Repr

def ValidCoord (D : Nat) (c : Coord) : Prop :=
  c.height ≤ D ∧ c.index < 2 ^ (D - c.height)

def ValidTerminal (D : Nat) (c : Coord) : Prop :=
  c.height < D ∧ c.index < 2 ^ (D - c.height)

/-- Endpoints of the half-open interval in Python's `leaf_interval`. -/
def leafStart (c : Coord) : Nat := c.index * 2 ^ c.height

def leafEnd (c : Coord) : Nat := (c.index + 1) * 2 ^ c.height

def parentCoord (c : Coord) : Coord := ⟨c.height + 1, c.index / 2⟩

def leftChild (p : Coord) : Coord := ⟨p.height - 1, 2 * p.index⟩

def rightChild (p : Coord) : Coord := ⟨p.height - 1, 2 * p.index + 1⟩

theorem leafInterval_width (c : Coord) :
    leafEnd c - leafStart c = 2 ^ c.height ∧ 0 < 2 ^ c.height := by
  constructor
  · simp [leafEnd, leafStart, Nat.add_mul]
  · exact Nat.pow_pos (by decide : 0 < 2)

theorem leafEnd_le_two_pow {D : Nat} {c : Coord} (hc : ValidCoord D c) :
    leafEnd c ≤ 2 ^ D := by
  calc
    leafEnd c ≤ 2 ^ (D - c.height) * 2 ^ c.height :=
      Nat.mul_le_mul_right _ hc.2
    _ = 2 ^ D := by rw [← Nat.pow_add, Nat.sub_add_cancel hc.1]

theorem parent_interval_partition (p : Coord) (hp : 0 < p.height) :
    leafStart (leftChild p) = leafStart p ∧
    leafEnd (leftChild p) = leafStart (rightChild p) ∧
    leafEnd (rightChild p) = leafEnd p := by
  have scale : 2 ^ p.height = 2 * 2 ^ (p.height - 1) := by
    conv => lhs; rw [show p.height = p.height - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  change 2 * p.index * 2 ^ (p.height - 1) = p.index * 2 ^ p.height ∧
    leafEnd (leftChild p) = leafStart (rightChild p) ∧
    (2 * p.index + 1 + 1) * 2 ^ (p.height - 1) = (p.index + 1) * 2 ^ p.height
  rw [scale, show 2 * p.index + 1 + 1 = 2 * (p.index + 1) by omega]
  exact ⟨by rw [Nat.mul_comm 2 p.index, Nat.mul_assoc], rfl,
    by rw [Nat.mul_comm 2 (p.index + 1), Nat.mul_assoc]⟩

/-- Adjacent endpoint check in `is_canonical_dfs_prefix_free`. -/
def StrictlyOrdered : List Coord → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => leafEnd a ≤ leafStart b ∧ StrictlyOrdered (b :: rest)

def IsCanonicalCut (D : Nat) (cs : List Coord) : Prop :=
  (∀ c ∈ cs, ValidTerminal D c) ∧ StrictlyOrdered cs

private theorem positiveWidth (c : Coord) : leafStart c < leafEnd c := by
  obtain ⟨w, pos⟩ := leafInterval_width c
  omega

theorem strictlyOrdered_pairwise_disjoint {cs : List Coord} (hs : StrictlyOrdered cs) :
    cs.Pairwise (fun a b => leafEnd a ≤ leafStart b ∧ a ≠ b) := by
  induction cs with
  | nil => exact .nil
  | cons a tail ih =>
    cases tail with
    | nil => exact .cons (by simp) .nil
    | cons b rest =>
      have ordered := ih (show StrictlyOrdered (b :: rest) from hs.2)
      refine .cons ?_ ordered
      intro c hc
      have sep : leafEnd a ≤ leafStart c := by
        rcases List.mem_cons.mp hc with rfl | h
        · exact hs.1
        · exact Nat.le_trans hs.1 (Nat.le_trans (Nat.le_of_lt (positiveWidth b))
            ((List.pairwise_cons.mp ordered).1 c h).1)
      exact ⟨sep, by intro e; subst c; exact (Nat.not_lt_of_ge sep) (positiveWidth a)⟩

theorem canonicalCut_nodup {D : Nat} {cs : List Coord} (hc : IsCanonicalCut D cs) :
    cs.Nodup :=
  (strictlyOrdered_pairwise_disjoint hc.2).imp (by intro a b h; exact h.2)

example : IsCanonicalCut 3 [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 2⟩, ⟨0, 6⟩] := by
  constructor
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ValidTerminal <;> decide
  · exact ⟨by decide, by decide, by decide, by decide, by decide, trivial⟩

example : IsCanonicalCut 3 [⟨1, 0⟩, ⟨0, 1⟩] → False := by
  intro hc
  have bad : leafEnd ⟨1, 0⟩ ≤ leafStart ⟨0, 1⟩ := hc.2.1
  exact (by decide : ¬ leafEnd ⟨1, 0⟩ ≤ leafStart ⟨0, 1⟩) bad

universe u
variable {Node : Type u}

def evalSubtree (leaves : Nat → Node) (merge : Nat → Nat → Node → Node → Node) :
    Nat → Nat → Node
  | 0, i => leaves i
  | h + 1, i => merge (h + 1) i (evalSubtree leaves merge h (2 * i))
      (evalSubtree leaves merge h (2 * i + 1))

/-- The parity-sensitive fold in `fxmss_climb`. -/
def fxmssClimb (merge : Nat → Nat → Node → Node → Node) :
    Nat → Nat → Node → List Node → Node
  | _, _, v, [] => v
  | h, i, v, s :: ss =>
    fxmssClimb merge (h + 1) (i / 2)
      (if i % 2 = 0 then merge (h + 1) (i / 2) v s else merge (h + 1) (i / 2) s v) ss

def authPath (leaves : Nat → Node) (merge : Nat → Nat → Node → Node → Node) :
    Nat → Nat → Nat → List Node
  | _, _, 0 => []
  | h, i, n + 1 =>
    evalSubtree leaves merge h (if i % 2 = 0 then i + 1 else i - 1) ::
      authPath leaves merge (h + 1) (i / 2) n

variable (leaves : Nat → Node) (merge : Nat → Nat → Node → Node → Node)

theorem fxmssClimb_authPath_eq_evalSubtree (h idx steps : Nat) :
    fxmssClimb merge h idx (evalSubtree leaves merge h idx) (authPath leaves merge h idx steps) =
      evalSubtree leaves merge (h + steps) (idx / 2 ^ steps) := by
  induction steps generalizing h idx with
  | zero => simp [authPath, fxmssClimb]
  | succ n ih =>
    rw [authPath, fxmssClimb]
    have up :
        (if idx % 2 = 0 then
          merge (h + 1) (idx / 2) (evalSubtree leaves merge h idx)
            (evalSubtree leaves merge h (if idx % 2 = 0 then idx + 1 else idx - 1))
        else
          merge (h + 1) (idx / 2)
            (evalSubtree leaves merge h (if idx % 2 = 0 then idx + 1 else idx - 1))
            (evalSubtree leaves merge h idx)) = evalSubtree leaves merge (h + 1) (idx / 2) := by
      rw [evalSubtree]
      by_cases even : idx % 2 = 0
      · rw [if_pos even, if_pos even, show 2 * (idx / 2) = idx by omega]
      · rw [if_neg even, if_neg even, show 2 * (idx / 2) + 1 = idx by omega,
          show 2 * (idx / 2) = idx - 1 by omega]
    rw [up, ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2,
      show h + 1 + n = h + (n + 1) by omega]

theorem fxmssClimb_reaches_root {D h idx : Nat} (hh : h ≤ D) (hi : idx < 2 ^ (D - h)) :
    fxmssClimb merge h idx (evalSubtree leaves merge h idx) (authPath leaves merge h idx (D - h)) =
      evalSubtree leaves merge D 0 := by
  rw [fxmssClimb_authPath_eq_evalSubtree, Nat.div_eq_of_lt hi, Nat.add_sub_of_le hh]

-- UXMSS(2) translated down by 253 levels.
example : (authPath leaves merge 1 1 1).length = 1 ∧
    fxmssClimb merge 1 1 (evalSubtree leaves merge 1 1) (authPath leaves merge 1 1 1) =
      evalSubtree leaves merge 2 0 :=
  ⟨rfl, fxmssClimb_reaches_root leaves merge (D := 2) (h := 1) (idx := 1) (by decide) (by decide)⟩

example (i : Nat) (hi : i = 1 ∨ i = 0) : (authPath leaves merge 0 i 2).length = 2 ∧
    fxmssClimb merge 0 i (leaves i) (authPath leaves merge 0 i 2) = evalSubtree leaves merge 2 0 :=
  ⟨rfl, fxmssClimb_reaches_root leaves merge (D := 2) (h := 0) (idx := i) (by decide) (by omega)⟩

variable (empty : Node) (boundary : Coord → Option Node)

/-- A supplied value stops descent. Missing internal nodes expand both children. -/
def reconstructFromBoundary (empty : Node) (merge : Nat → Nat → Node → Node → Node)
    (boundary : Coord → Option Node) : Nat → Nat → Node
  | 0, i => (boundary ⟨0, i⟩).getD empty
  | k + 1, i =>
    match boundary ⟨k + 1, i⟩ with
    | some v => v
    | none => merge (k + 1) i
        (reconstructFromBoundary empty merge boundary k (2 * i))
        (reconstructFromBoundary empty merge boundary k (2 * i + 1))

def ValidBoundary (leaves : Nat → Node) (empty : Node)
    (merge : Nat → Nat → Node → Node → Node) (boundary : Coord → Option Node) (D : Nat) : Prop :=
  (∀ c v, boundary c = some v → v = evalSubtree leaves merge c.height c.index) ∧
  (∀ i, i < 2 ^ D → (∀ h, h ≤ D → boundary ⟨h, i / 2 ^ h⟩ = none) → leaves i = empty)

theorem reconstructFromBoundary_eq_evalSubtree {D k idx : Nat}
    (hb : ValidBoundary leaves empty merge boundary D) (hc : ValidCoord D ⟨k, idx⟩)
    (hopen : ∀ h, k < h → h ≤ D → boundary ⟨h, idx / 2 ^ (h - k)⟩ = none) :
    reconstructFromBoundary empty merge boundary k idx = evalSubtree leaves merge k idx := by
  induction k generalizing idx with
  | zero =>
    rw [reconstructFromBoundary]
    cases e : boundary ⟨0, idx⟩ with
    | some v => exact hb.1 _ _ e
    | none =>
      have bound : idx < 2 ^ D := by simpa using (show idx < 2 ^ (D - 0) from hc.2)
      apply Eq.symm
      apply hb.2 idx bound
      intro h hd
      cases h with
      | zero => simpa using e
      | succ n => simpa using hopen (n + 1) (Nat.zero_lt_succ n) hd
  | succ k ih =>
    rw [reconstructFromBoundary]
    cases e : boundary ⟨k + 1, idx⟩ with
    | some v => exact hb.1 _ _ e
    | none =>
      change k + 1 ≤ D ∧ idx < 2 ^ (D - (k + 1)) at hc
      have scale : 2 ^ (D - k) = 2 ^ (D - (k + 1)) * 2 := by
        rw [show D - k = D - (k + 1) + 1 by omega, Nat.pow_succ]
      have left : ValidCoord D ⟨k, 2 * idx⟩ :=
        ⟨by change k ≤ D; omega, by change 2 * idx < 2 ^ (D - k); rw [scale]; omega⟩
      have right : ValidCoord D ⟨k, 2 * idx + 1⟩ :=
        ⟨by change k ≤ D; omega, by change 2 * idx + 1 < 2 ^ (D - k); rw [scale]; omega⟩
      have childOpen (i : Nat) (parent : i / 2 = idx) (h : Nat) (above : k < h) (hd : h ≤ D) :
          boundary ⟨h, i / 2 ^ (h - k)⟩ = none := by
        rw [show h - k = h - (k + 1) + 1 by omega, Nat.pow_succ,
          Nat.mul_comm (2 ^ (h - (k + 1))) 2, ← Nat.div_div_eq_div_mul, parent]
        by_cases atParent : h = k + 1
        · subst h
          simpa using e
        · exact hopen h (by omega) hd
      change merge (k + 1) idx (reconstructFromBoundary empty merge boundary k (2 * idx))
        (reconstructFromBoundary empty merge boundary k (2 * idx + 1)) = _
      rw [evalSubtree, ih left (childOpen _ (by omega)), ih right (childOpen _ (by omega))]

theorem reconstructFromBoundary_root_eq {D : Nat} (hb : ValidBoundary leaves empty merge boundary D) :
    reconstructFromBoundary empty merge boundary D 0 = evalSubtree leaves merge D 0 :=
  reconstructFromBoundary_eq_evalSubtree leaves merge empty boundary hb
    ⟨Nat.le_refl D, Nat.pow_pos (by decide : 0 < 2)⟩ (by intro h above hd; omega)

theorem evalSubtree_all_empty (neutral : ∀ lvl i, merge lvl i empty empty = empty)
    (k idx : Nat) (he : ∀ j, leafStart ⟨k, idx⟩ ≤ j → j < leafEnd ⟨k, idx⟩ → leaves j = empty) :
    evalSubtree leaves merge k idx = empty := by
  induction k generalizing idx with
  | zero =>
    exact he idx (by simp [leafStart]) (by simp [leafEnd])
  | succ k ih =>
    obtain ⟨lo, mid, hi⟩ := parent_interval_partition ⟨k + 1, idx⟩ (Nat.zero_lt_succ k)
    have lp := positiveWidth (leftChild ⟨k + 1, idx⟩)
    have rp := positiveWidth (rightChild ⟨k + 1, idx⟩)
    have l := ih (2 * idx) (by
      intro j a b
      change leafStart (leftChild ⟨k + 1, idx⟩) ≤ j at a
      change j < leafEnd (leftChild ⟨k + 1, idx⟩) at b
      exact he j (by omega) (by omega))
    have r := ih (2 * idx + 1) (by
      intro j a b
      change leafStart (rightChild ⟨k + 1, idx⟩) ≤ j at a
      change j < leafEnd (rightChild ⟨k + 1, idx⟩) at b
      exact he j (by omega) (by omega))
    rw [evalSubtree, l, r, neutral]

/-- Comparison with an independently supplied root for honest column data. -/
theorem columnMultiproof_binds_external_root {D : Nat}
    (hb : ValidBoundary leaves empty merge boundary D) (expectedRoot : Node) :
    reconstructFromBoundary empty merge boundary D 0 = expectedRoot ↔
      evalSubtree leaves merge D 0 = expectedRoot := by
  rw [reconstructFromBoundary_root_eq leaves merge empty boundary hb]

-- Column zero opens its sibling and the entire right subtree as frontier data.
example :
    let data : Nat → Bool := fun _ => true
    let combine : Nat → Nat → Bool → Bool → Bool := fun _ _ l r => l || r
    let supplied : Coord → Option Bool := fun c =>
      if c = ⟨0, 0⟩ ∨ c = ⟨0, 1⟩ ∨ c = ⟨1, 1⟩ then some true else none
    ValidBoundary data false combine supplied 2 ∧
      reconstructFromBoundary false combine supplied 2 0 = true := by
  intro data combine supplied
  have valid : ValidBoundary data false combine supplied 2 := by
    constructor
    · intro c v e
      unfold supplied at e
      split at e
      · rename_i present
        cases e
        rcases present with rfl | rfl | rfl <;> rfl
      · contradiction
    · intro i bound absent
      have leaf := absent 0 (by decide)
      have parent := absent 1 (by decide)
      change i < 4 at bound
      have pos : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases pos with rfl | rfl | rfl | rfl
      · exact absurd leaf (by unfold supplied; decide : ¬ supplied ⟨0, 0⟩ = none)
      · exact absurd leaf (by unfold supplied; decide : ¬ supplied ⟨0, 1⟩ = none)
      · exact absurd parent (by unfold supplied; decide : ¬ supplied ⟨1, 1⟩ = none)
      · exact absurd parent (by unfold supplied; decide : ¬ supplied ⟨1, 1⟩ = none)
  exact ⟨valid, (columnMultiproof_binds_external_root data combine false supplied valid true).mpr rfl⟩

def ancestorCoord (c : Coord) : Nat → Coord
  | 0 => c
  | n + 1 => parentCoord (ancestorCoord c n)

theorem parentCoord_contains (c : Coord) :
    leafStart (parentCoord c) ≤ leafStart c ∧ leafEnd c ≤ leafEnd (parentCoord c) := by
  change c.index / 2 * 2 ^ (c.height + 1) ≤ c.index * 2 ^ c.height ∧
    (c.index + 1) * 2 ^ c.height ≤ (c.index / 2 + 1) * 2 ^ (c.height + 1)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ c.height) 2, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by omega), Nat.mul_le_mul_right _ (by omega)⟩

private theorem ancestor_formula (c : Coord) (n : Nat) :
    ancestorCoord c n = ⟨c.height + n, c.index / 2 ^ n⟩ := by
  induction n with
  | zero => simp [ancestorCoord]
  | succ n ih =>
    rw [ancestorCoord, ih]
    simp only [parentCoord, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.add_assoc c.height n 1]

theorem ancestorCoord_reaches_root {D : Nat} {c : Coord} (hc : ValidCoord D c) :
    ancestorCoord c (D - c.height) = ⟨D, 0⟩ := by
  rw [ancestor_formula, Nat.add_sub_of_le hc.1, Nat.div_eq_of_lt hc.2]

private theorem compareHeights (a b : Coord) (h : a.height ≤ b.height) :
    leafEnd a ≤ leafStart b ∨ leafEnd b ≤ leafStart a ∨
      (leafStart b ≤ leafStart a ∧ leafEnd a ≤ leafEnd b) := by
  have scale : 2 ^ b.height = 2 ^ (b.height - a.height) * 2 ^ a.height := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  unfold leafEnd leafStart
  rw [scale, ← Nat.mul_assoc, ← Nat.mul_assoc]
  by_cases before : a.index < b.index * 2 ^ (b.height - a.height)
  · exact Or.inl (Nat.mul_le_mul_right _ (by omega))
  have lo : b.index * 2 ^ (b.height - a.height) ≤ a.index := by omega
  by_cases hi : a.index < (b.index + 1) * 2 ^ (b.height - a.height)
  · exact Or.inr (Or.inr ⟨Nat.mul_le_mul_right _ lo, Nat.mul_le_mul_right _ (by omega)⟩)
  · exact Or.inr (Or.inl (Nat.mul_le_mul_right _ (by omega)))

theorem dyadic_intervals_disjoint_or_nested (a b : Coord) :
    (leafEnd a ≤ leafStart b ∨ leafEnd b ≤ leafStart a) ∨
    (a.height ≤ b.height ∧ leafStart b ≤ leafStart a ∧ leafEnd a ≤ leafEnd b) ∨
    (b.height ≤ a.height ∧ leafStart a ≤ leafStart b ∧ leafEnd b ≤ leafEnd a) := by
  rcases Nat.le_total a.height b.height with h | h
  · rcases compareHeights a b h with l | r | inside
    · exact .inl (.inl l)
    · exact .inl (.inr r)
    · exact .inr (.inl ⟨h, inside⟩)
  · rcases compareHeights b a h with l | r | inside
    · exact .inl (.inr l)
    · exact .inl (.inl r)
    · exact .inr (.inr ⟨h, inside⟩)

end PqSliceAlgebra.Slice
