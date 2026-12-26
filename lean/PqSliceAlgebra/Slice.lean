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

def siblingCoord (c : Coord) : Coord :=
  ⟨c.height, if c.index % 2 = 0 then c.index + 1 else c.index - 1⟩

private theorem sibling_ne_self (h i : Nat) : siblingCoord ⟨h, i⟩ ≠ ⟨h, i⟩ := by
  intro e
  have bad := congrArg Coord.index e
  change (if i % 2 = 0 then i + 1 else i - 1) = i at bad
  split at bad <;> omega

private def siblingValues : Nat → Nat → List Node → Coord → Option Node
  | _, _, [], _ => none
  | h, i, v :: vs, c =>
    if c = siblingCoord ⟨h, i⟩ then some v else siblingValues (h + 1) (i / 2) vs c

def singletonAuthBoundary (h i : Nat) (v : Node) (ss : List Node) (c : Coord) : Option Node :=
  if c = ⟨h, i⟩ then some v else siblingValues h i ss c

private theorem belowPath (h i : Nat) (ss : List Node) (c : Coord) (lt : c.height < h) :
    siblingValues h i ss c = none := by
  induction ss generalizing h i with
  | nil => rfl
  | cons v vs ih =>
    have ne : c ≠ siblingCoord ⟨h, i⟩ := fun e => by
      have eq : c.height = h := congrArg Coord.height e
      omega
    rw [siblingValues, if_neg ne, ih _ _ (by omega)]

private theorem climbBoundary (empty : Node) (merge : Nat → Nat → Node → Node → Node)
    (boundary : Coord → Option Node) (h i : Nat) (v : Node) (ss : List Node)
    (atNode : reconstructFromBoundary empty merge boundary h i = v)
    (above : ∀ c : Coord, h ≤ c.height → c ≠ ⟨h, i⟩ → boundary c = siblingValues h i ss c) :
    reconstructFromBoundary empty merge boundary (h + ss.length) (i / 2 ^ ss.length) =
      fxmssClimb merge h i v ss := by
  induction ss generalizing h i v with
  | nil => simpa [fxmssClimb] using atNode
  | cons s ss ih =>
    have higherBoundary (c : Coord) (hc : h < c.height) :
        boundary c = siblingValues (h + 1) (i / 2) ss c := by
      have diff (j : Nat) : c ≠ ⟨h, j⟩ := fun e => by
        have eq : c.height = h := congrArg Coord.height e
        omega
      have other : c ≠ siblingCoord ⟨h, i⟩ := by
        unfold siblingCoord
        exact diff _
      rw [above c (by omega) (diff i), siblingValues, if_neg other]
    have sib : boundary (siblingCoord ⟨h, i⟩) = some s := by
      rw [above (siblingCoord ⟨h, i⟩) (Nat.le_refl h) (sibling_ne_self h i),
        siblingValues, if_pos rfl]
    have read (j : Nat) (hj : boundary ⟨h, j⟩ = some s) :
        reconstructFromBoundary empty merge boundary h j = s := by
      cases h <;> simp [reconstructFromBoundary, hj]
    rw [List.length_cons, fxmssClimb, Nat.pow_succ, Nat.mul_comm (2 ^ ss.length) 2,
      ← Nat.div_div_eq_div_mul, show h + (ss.length + 1) = h + 1 + ss.length by omega]
    apply ih
    · rw [reconstructFromBoundary, higherBoundary ⟨h + 1, i / 2⟩ (Nat.lt_succ_self h)]
      have miss : siblingValues (h + 1) (i / 2) ss ⟨h + 1, i / 2⟩ = none := by
        cases ss with
        | nil => rfl
        | cons a rest =>
          rw [siblingValues, if_neg (Ne.symm (sibling_ne_self (h + 1) (i / 2))),
            belowPath _ _ _ _ (by simp)]
      simp only [miss]
      unfold siblingCoord at sib
      by_cases even : i % 2 = 0
      · rw [if_pos even] at sib
        simp only [if_pos even]
        rw [show 2 * (i / 2) = i by omega, atNode, read _ sib]
      · rw [if_neg even] at sib
        simp only [if_neg even]
        rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega,
          atNode, read _ sib]
    · exact fun c hc _ => higherBoundary c hc

theorem reconstructFromBoundary_singletonAuth_eq_fxmssClimb
    (empty : Node) (merge : Nat → Nat → Node → Node → Node)
    {D h idx : Nat} (termVal : Node) (siblings : List Node)
    (hh : h ≤ D) (hi : idx < 2 ^ (D - h)) (hlen : siblings.length = D - h) :
    reconstructFromBoundary empty merge (singletonAuthBoundary h idx termVal siblings) D 0 =
      fxmssClimb merge h idx termVal siblings := by
  have eq := climbBoundary empty merge (singletonAuthBoundary h idx termVal siblings)
    h idx termVal siblings (by cases h <;> simp [reconstructFromBoundary, singletonAuthBoundary])
    (by intro c _ ne; unfold singletonAuthBoundary; exact if_neg ne)
  rw [hlen, Nat.add_sub_of_le hh, Nat.div_eq_of_lt hi] at eq
  exact eq

private def Below (a b : Coord) : Prop := ∃ k, ancestorCoord a k = b

private theorem belowSelf (a : Coord) : Below a a := ⟨0, rfl⟩

private theorem belowTrans {a b c : Coord} (ab : Below a b) (bc : Below b c) : Below a c := by
  obtain ⟨i, rfl⟩ := ab
  obtain ⟨j, rfl⟩ := bc
  refine ⟨i + j, ?_⟩
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, ancestorCoord, ih, ancestorCoord]

private theorem belowInfo {a b : Coord} (h : Below a b) :
    a.height ≤ b.height ∧ leafStart b ≤ leafStart a ∧ leafEnd a ≤ leafEnd b := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | succ n ih =>
    rw [ancestorCoord]
    obtain ⟨l, r⟩ := parentCoord_contains (ancestorCoord a n)
    exact ⟨Nat.le.step ih.1, Nat.le_trans l ih.2.1, Nat.le_trans ih.2.2 r⟩

private theorem belowOfInside {a b : Coord} (h : a.height ≤ b.height)
    (lo : leafStart b ≤ leafStart a) (hi : leafEnd a ≤ leafEnd b) : Below a b := by
  let c := ancestorCoord a (b.height - a.height)
  have he : c.height = b.height := by
    simp only [c, ancestor_formula, Nat.add_sub_of_le h]
  obtain ⟨_, l, r⟩ := belowInfo (show Below a c from ⟨b.height - a.height, rfl⟩)
  have pos := positiveWidth a
  have eq : c.index = b.index := by
    apply Classical.byContradiction
    intro ne
    by_cases lt : c.index < b.index
    · have sep : leafEnd c ≤ leafStart b := by
        unfold leafEnd leafStart
        rw [he]
        exact Nat.mul_le_mul_right _ lt
      omega
    · have sep : leafEnd b ≤ leafStart c := by
        unfold leafEnd leafStart
        rw [he]
        exact Nat.mul_le_mul_right _ (by omega : b.index + 1 ≤ c.index)
      omega
  exact ⟨b.height - a.height, show c = b from by rw [show c = Coord.mk c.height c.index from rfl, he, eq]⟩

private theorem splitBelow {x p : Coord} (h : Below x p) (ne : x ≠ p) :
    Below (parentCoord x) p ∧ x.height < p.height := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact False.elim (ne rfl)
  | succ k =>
    constructor
    · refine ⟨k, ?_⟩
      clear ne
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg parentCoord ih
    · rw [ancestor_formula]
      change x.height < x.height + (k + 1)
      omega

private theorem belowValid {x p : Coord} {D : Nat} (hv : ValidCoord D p) (h : Below x p) :
    ValidCoord D x := by
  obtain ⟨ht, _, hi⟩ := belowInfo h
  have le := Nat.le_trans ht hv.1
  have bound := Nat.le_trans hi (leafEnd_le_two_pow hv)
  unfold leafEnd at bound
  rw [show 2 ^ D = 2 ^ (D - x.height) * 2 ^ x.height by
    rw [← Nat.pow_add, Nat.sub_add_cancel le]] at bound
  exact ⟨le, Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide : 0 < 2))⟩

def InSpine (sel : List Coord) (c : Coord) : Prop :=
  ∃ t ∈ sel, ∃ k : Nat, ancestorCoord t k = c

def InFrontier (D : Nat) (sel : List Coord) (c : Coord) : Prop :=
  ValidCoord D c ∧ ¬ InSpine sel c ∧ c.height < D ∧ InSpine sel (parentCoord c) ∧
    parentCoord c ∉ sel

def InHidden (D : Nat) (sel : List Coord) (c : Coord) : Prop :=
  ValidCoord D c ∧ ¬ InSpine sel c ∧ ¬ InFrontier D sel c ∧
    ∃ f, InFrontier D sel f ∧ f.height > c.height ∧
      leafStart f ≤ leafStart c ∧ leafEnd c ≤ leafEnd f

private theorem spineUp {sel : List Coord} {a b : Coord} (ha : InSpine sel a)
    (h : Below a b) : InSpine sel b := by
  obtain ⟨t, ht, ht'⟩ := ha
  exact ⟨t, ht, belowTrans ht' h⟩

private theorem rootSpine {D : Nat} {sel : List Coord} (hc : IsCanonicalCut D sel)
    (hne : sel ≠ []) : InSpine sel ⟨D, 0⟩ := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ sel := by
    cases sel with
    | nil => exact False.elim (hne rfl)
    | cons a rest => exact ⟨a, by simp⟩
  have v := hc.1 t ht
  exact ⟨t, ht, D - t.height, ancestorCoord_reaches_root (c := t) (D := D) ⟨Nat.le_of_lt v.1, v.2⟩⟩

private theorem findFrontier {D : Nat} {sel : List Coord} (hc : IsCanonicalCut D sel)
    (hne : sel ≠ []) (c : Coord) (hv : ValidCoord D c) (hs : ¬ InSpine sel c)
    (adm : ∀ t ∈ sel, Below c t → c = t) :
    ∃ f, InFrontier D sel f ∧ Below c f := by
  suffices ∀ n : Nat, c.height + n = D → ∃ f, InFrontier D sel f ∧ Below c f from
    this _ (Nat.add_sub_of_le hv.1)
  intro n
  induction n generalizing c with
  | zero =>
    intro e
    have root := ancestorCoord_reaches_root hv
    rw [show D - c.height = 0 by omega, ancestorCoord] at root
    exact False.elim (hs (root.symm ▸ rootSpine hc hne))
  | succ n ih =>
    intro e
    by_cases up : InSpine sel (parentCoord c)
    · exact ⟨c, ⟨hv, hs, by omega, up, fun m => by
        have e' := adm _ m ⟨1, rfl⟩
        have he := congrArg Coord.height e'
        simp [parentCoord] at he⟩, belowSelf c⟩
    have pv : ValidCoord D (parentCoord c) := by
      have hi := hv.2
      rw [show D - c.height = n + 1 by omega, Nat.pow_succ] at hi
      unfold ValidCoord parentCoord
      change c.height + 1 ≤ D ∧ c.index / 2 < 2 ^ (D - (c.height + 1))
      rw [show D - (c.height + 1) = n by omega]
      constructor <;> omega
    obtain ⟨f, hf, below⟩ := ih _ pv up (by
      intro t ht h
      have eq := adm t ht (belowTrans (show Below c (parentCoord c) from ⟨1, rfl⟩) h)
      have bad := (belowInfo h).1
      rw [← eq] at bad
      exact False.elim (Nat.not_succ_le_self _ bad)) (by change c.height + 1 + n = D; omega)
    exact ⟨f, hf, belowTrans (show Below c (parentCoord c) from ⟨1, rfl⟩) below⟩

theorem cut_partition_trichotomy {D : Nat} {sel : List Coord} {c : Coord}
    (hc : IsCanonicalCut D sel) (hne : sel ≠ []) (hv : ValidCoord D c)
    (hadm : ¬ ∃ t ∈ sel, c.height < t.height ∧
      leafStart t ≤ leafStart c ∧ leafEnd c ≤ leafEnd t) :
    (InSpine sel c ∧ ¬ InFrontier D sel c ∧ ¬ InHidden D sel c) ∨
    (¬ InSpine sel c ∧ InFrontier D sel c ∧ ¬ InHidden D sel c) ∨
    (¬ InSpine sel c ∧ ¬ InFrontier D sel c ∧ InHidden D sel c) := by
  by_cases hs : InSpine sel c
  · exact .inl ⟨hs, fun h => h.2.1 hs, fun h => h.2.1 hs⟩
  by_cases hf : InFrontier D sel c
  · exact .inr (.inl ⟨hs, hf, fun h => h.2.2.1 hf⟩)
  obtain ⟨f, front, below⟩ := findFrontier hc hne c hv hs (by
    intro t ht h
    apply Classical.byContradiction
    intro ne
    exact hadm ⟨t, ht, (splitBelow h ne).2, (belowInfo h).2⟩)
  have lt := (splitBelow below (fun e => hf (e.symm ▸ front))).2
  exact .inr (.inr ⟨hs, hf, hv, hs, hf, f, front, lt, (belowInfo below).2⟩)

private theorem frontierSeparate {D : Nat} {sel : List Coord} {a b : Coord}
    (ha : InFrontier D sel a) (hb : InFrontier D sel b) (hne : a ≠ b) (h : Below a b) : False :=
  hb.2.1 (spineUp ha.2.2.2.1 (splitBelow h hne).1)

theorem frontier_antichain_disjoint {D : Nat} {sel : List Coord} {a b : Coord}
    (_hc : IsCanonicalCut D sel) (ha : InFrontier D sel a)
    (hb : InFrontier D sel b) (hne : a ≠ b) :
    leafEnd a ≤ leafStart b ∨ leafEnd b ≤ leafStart a := by
  rcases dyadic_intervals_disjoint_or_nested a b with sep | ⟨h, l, r⟩ | ⟨h, l, r⟩
  · exact sep
  · exact False.elim (frontierSeparate ha hb hne (belowOfInside h l r))
  · exact False.elim (frontierSeparate hb ha (Ne.symm hne) (belowOfInside h l r))

private structure Visit where
  spine : List Coord
  frontier : List Coord
  tips : List Coord

private def touches (sel : List Coord) (p : Coord) : Bool :=
  sel.any fun t => decide (t.height ≤ p.height ∧ leafStart p ≤ leafStart t ∧ leafEnd t ≤ leafEnd p)

private theorem touches_iff (sel : List Coord) (p : Coord) : touches sel p = true ↔ InSpine sel p := by
  simp only [touches, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, h, l, r⟩
    exact ⟨t, ht, belowOfInside h l r⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, belowInfo h⟩

private def scan (sel : List Coord) : Nat → Nat → Visit
  | 0, i =>
    if (⟨0, i⟩ : Coord) ∈ sel then ⟨[⟨0, i⟩], [], [⟨0, i⟩]⟩ else ⟨[], [⟨0, i⟩], []⟩
  | k + 1, i =>
    let p : Coord := ⟨k + 1, i⟩
    if p ∈ sel then ⟨[p], [], [p]⟩
    else if touches sel p then
      let l := scan sel k (2 * i)
      let r := scan sel k (2 * i + 1)
      ⟨p :: (l.spine ++ r.spine), l.frontier ++ r.frontier, l.tips ++ r.tips⟩
    else ⟨[], [p], []⟩

def spineCoords (D : Nat) (sel : List Coord) : List Coord := (scan sel D 0).spine

def frontierCoords (D : Nat) (sel : List Coord) : List Coord := (scan sel D 0).frontier

private theorem terminalOnly {D : Nat} {sel : List Coord} (hc : IsCanonicalCut D sel)
    {t x : Coord} (ht : t ∈ sel) (hx : x ∈ sel) (h : Below x t) : x = t := by
  obtain ⟨_, lo, hi⟩ := belowInfo h
  have pos := positiveWidth x
  have pair : sel.Pairwise (fun a b => leafEnd a ≤ leafStart b ∨ leafEnd b ≤ leafStart a) :=
    (strictlyOrdered_pairwise_disjoint hc.2).imp (by intro a b hab; exact .inl hab.1)
  apply Classical.byContradiction
  intro ne
  clear hc
  induction sel with
  | nil => simp at hx
  | cons a rest ih =>
    obtain ⟨headSep, tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp ht with et | mt
    · exact ne (ex.trans et.symm)
    · rw [← ex] at headSep
      have := headSep t mt
      omega
    · rw [← et] at headSep
      have := headSep x mx
      omega
    · exact ih mt mx tail

private theorem childCases {x : Coord} {k i : Nat} :
    Below x ⟨k + 1, i⟩ ↔ x = ⟨k + 1, i⟩ ∨ Below x ⟨k, 2 * i⟩ ∨ Below x ⟨k, 2 * i + 1⟩ := by
  constructor
  · rintro ⟨n, e⟩
    cases n with
    | zero => exact .inl e
    | succ n =>
      rw [ancestorCoord] at e
      generalize hy : ancestorCoord x n = y at e
      have ey := congrArg Coord.height e
      have ei := congrArg Coord.index e
      change y.height + 1 = k + 1 at ey
      change y.index / 2 = i at ei
      have h : y.height = k := by omega
      have alt : y.index = 2 * i ∨ y.index = 2 * i + 1 := by omega
      right
      rcases alt with a | b
      · exact .inl ⟨n, by rw [hy, show y = Coord.mk y.height y.index from rfl, h, a]⟩
      · exact .inr ⟨n, by rw [hy, show y = Coord.mk y.height y.index from rfl, h, b]⟩
  · rintro (rfl | ⟨n, e⟩ | ⟨n, e⟩)
    · exact belowSelf _
    · refine ⟨n + 1, ?_⟩
      rw [ancestorCoord, e]
      simp only [parentCoord]
      congr 1 <;> omega
    · refine ⟨n + 1, ?_⟩
      rw [ancestorCoord, e]
      simp only [parentCoord]
      congr 1 <;> omega

private def ListsAt (p : Coord) (P : Coord → Prop) (xs : List Coord) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ Below x p ∧ P x

private theorem joinLists {k i : Nat} {P : Coord → Prop} {xs ys : List Coord}
    (l : ListsAt ⟨k, 2 * i⟩ P xs) (r : ListsAt ⟨k, 2 * i + 1⟩ P ys) :
    (xs ++ ys).Nodup ∧ ∀ x, x ∈ xs ++ ys ↔
      x ≠ ⟨k + 1, i⟩ ∧ Below x ⟨k + 1, i⟩ ∧ P x := by
  have low (x : Coord) (hx : x ∈ xs ++ ys) : x.height ≤ k := by
    rcases List.mem_append.mp hx with a | b
    · exact (belowInfo ((l.2 x).mp a).1).1
    · exact (belowInfo ((r.2 x).mp b).1).1
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨l.1, r.1, ?_⟩
    intro x hx y hy eq
    subst y
    have le := (belowInfo ((l.2 x).mp hx).1).2.2
    have ge := (belowInfo ((r.2 x).mp hy).1).2.1
    have mid : leafEnd ⟨k, 2 * i⟩ = leafStart ⟨k, 2 * i + 1⟩ := rfl
    have pos := positiveWidth x
    omega
  · intro x
    constructor
    · intro hx
      have ne : x ≠ ⟨k + 1, i⟩ := by
        have := low x hx
        intro e
        rw [e] at this
        exact Nat.not_succ_le_self k this
      rw [List.mem_append, l.2, r.2] at hx
      rw [childCases]
      rcases hx with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨ne, .inr (.inl a), b⟩
      · exact ⟨ne, .inr (.inr a), b⟩
    · rw [List.mem_append, l.2, r.2, childCases]
      rintro ⟨ne, eq | a | b, hp⟩
      · exact False.elim (ne eq)
      · exact .inl ⟨a, hp⟩
      · exact .inr ⟨b, hp⟩

private theorem joinWithRoot {k i : Nat} {P : Coord → Prop} {xs ys : List Coord}
    (l : ListsAt ⟨k, 2 * i⟩ P xs) (r : ListsAt ⟨k, 2 * i + 1⟩ P ys)
    (hp : P ⟨k + 1, i⟩) : ListsAt ⟨k + 1, i⟩ P (⟨k + 1, i⟩ :: (xs ++ ys)) := by
  obtain ⟨nd, mem⟩ := joinLists l r
  refine ⟨List.nodup_cons.mpr ⟨fun h => ((mem _).mp h).1 rfl, nd⟩, ?_⟩
  intro x
  rw [List.mem_cons, mem]
  by_cases e : x = ⟨k + 1, i⟩
  · subst x
    exact iff_of_true (.inl rfl) ⟨belowSelf _, hp⟩
  · simp [e]

private theorem joinWithoutRoot {k i : Nat} {P : Coord → Prop} {xs ys : List Coord}
    (l : ListsAt ⟨k, 2 * i⟩ P xs) (r : ListsAt ⟨k, 2 * i + 1⟩ P ys)
    (hp : ¬ P ⟨k + 1, i⟩) : ListsAt ⟨k + 1, i⟩ P (xs ++ ys) := by
  obtain ⟨nd, mem⟩ := joinLists l r
  refine ⟨nd, fun x => ?_⟩
  rw [mem]
  exact ⟨And.right, fun h => ⟨fun e => hp (e ▸ h.2), h⟩⟩

private def Accurate (D : Nat) (sel : List Coord) (p : Coord) (v : Visit) : Prop :=
  ListsAt p (InSpine sel) v.spine ∧ ListsAt p (InFrontier D sel) v.frontier ∧
  ListsAt p (fun x => x ∈ sel) v.tips ∧
  2 * v.tips.length + v.frontier.length = v.spine.length + 1

private theorem singleAt {p : Coord} {P : Coord → Prop} (hp : P p)
    (uniqueAt : ∀ x, Below x p → P x → x = p) : ListsAt p P [p] := by
  refine ⟨by simp, fun x => ?_⟩
  rw [List.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨belowSelf _, hp⟩, fun h => uniqueAt x h.1 h.2⟩

private theorem noneAt {p : Coord} {P : Coord → Prop}
    (no : ∀ x, Below x p → P x → False) : ListsAt p P [] :=
  ⟨.nil, fun x => ⟨fun h => False.elim (List.not_mem_nil h),
    fun h => False.elim (no x h.1 h.2)⟩⟩

private theorem stopTerminal {D : Nat} {sel : List Coord} (hc : IsCanonicalCut D sel)
    {p : Coord} (hp : p ∈ sel) : Accurate D sel p ⟨[p], [], [p]⟩ := by
  have uniqueAt (x : Coord) (hx : Below x p) (hs : InSpine sel x) : x = p := by
    obtain ⟨t, ht, h⟩ := hs
    have eq := terminalOnly hc hp ht (belowTrans h hx)
    subst t
    apply Classical.byContradiction
    intro ne
    exact Nat.not_lt_of_ge (belowInfo h).1 (splitBelow hx ne).2
  have sp : InSpine sel p := ⟨p, hp, 0, rfl⟩
  refine ⟨singleAt sp uniqueAt, noneAt ?_, singleAt hp (fun _ h m => terminalOnly hc hp m h), rfl⟩
  intro x hx hf
  by_cases e : x = p
  · subst x
    exact hf.2.1 sp
  have eq := uniqueAt _ (splitBelow hx e).1 hf.2.2.2.1
  exact hf.2.2.2.2 (eq.symm ▸ hp)

private theorem stopFrontier {D : Nat} {sel : List Coord} {p : Coord}
    (hf : InFrontier D sel p) : Accurate D sel p ⟨[], [p], []⟩ := by
  refine ⟨noneAt (fun _ h s => hf.2.1 (spineUp s h)), singleAt hf ?_,
    noneAt (fun x h m => hf.2.1 ⟨x, m, h⟩), rfl⟩
  intro x h hx
  apply Classical.byContradiction
  intro ne
  exact frontierSeparate hx hf ne h

private theorem scan_correct {D : Nat} {sel : List Coord} (hc : IsCanonicalCut D sel)
    (k i : Nat) (hv : ValidCoord D ⟨k, i⟩)
    (active : InSpine sel ⟨k, i⟩ ∨ InFrontier D sel ⟨k, i⟩) :
    Accurate D sel ⟨k, i⟩ (scan sel k i) := by
  induction k generalizing i with
  | zero =>
    rw [scan]
    split
    · rename_i mem
      exact stopTerminal hc mem
    · rename_i miss
      apply stopFrontier
      rcases active with ⟨t, ht, n, e⟩ | hf
      · rw [ancestor_formula] at e
        have h := congrArg Coord.height e
        simp at h
        have hn : n = 0 := by omega
        subst n
        rw [← ancestor_formula] at e
        change t = ⟨0, i⟩ at e
        rw [e] at ht
        exact False.elim (miss ht)
      · exact hf
  | succ k ih =>
    simp only [scan]
    split
    · rename_i mem
      exact stopTerminal hc mem
    · rename_i miss
      split
      · rename_i yes
        have sp := (touches_iff _ _).mp yes
        have child (j : Nat) (eq : parentCoord ⟨k, j⟩ = ⟨k + 1, i⟩) :
            Accurate D sel ⟨k, j⟩ (scan sel k j) := by
          have v := belowValid hv (show Below ⟨k, j⟩ ⟨k + 1, i⟩ from ⟨1, eq⟩)
          apply ih j v
          by_cases s : InSpine sel ⟨k, j⟩
          · exact .inl s
          · exact .inr ⟨v, s, Nat.lt_of_succ_le hv.1, eq.symm ▸ sp, fun m => miss (eq ▸ m)⟩
        obtain ⟨ls, lf, lt, lc⟩ := child (2 * i) (by simp only [parentCoord]; congr 1 <;> omega)
        obtain ⟨rs, rf, rt, rc⟩ := child (2 * i + 1) (by simp only [parentCoord]; congr 1 <;> omega)
        refine ⟨joinWithRoot ls rs sp, joinWithoutRoot lf rf (fun f => f.2.1 sp),
          joinWithoutRoot lt rt miss, ?_⟩
        simp only [List.length_cons, List.length_append]
        omega
      · rename_i no
        apply stopFrontier
        exact active.resolve_left (fun s => no ((touches_iff _ _).mpr s))

private theorem equalLengths {xs ys : List Coord} (dx : xs.Nodup) (dy : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr (by simp)))
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ((same a).mp (by simp))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp dx
    obtain ⟨dl, dr, sep⟩ := List.pairwise_append.mp dy
    obtain ⟨away, rest⟩ := List.nodup_cons.mp dr
    have nd : (l ++ r).Nodup := List.pairwise_append.mpr
      ⟨dl, rest, fun x hx y hy => sep x hx y (List.mem_cons_of_mem _ hy)⟩
    have eq := ih tail nd (by
      intro x
      by_cases e : x = a
      · subst x
        have left : a ∉ l := fun m => sep a m a (by simp) rfl
        simp [fresh, left, away]
      · simpa [e] using same x)
    simp only [List.length_append, List.length_cons] at eq ⊢
    omega

theorem cut_frontier_count_identity {D : Nat} {sel : List Coord}
    (hc : IsCanonicalCut D sel) (hne : sel ≠ []) :
    (∀ c, ValidCoord D c → (c ∈ spineCoords D sel ↔ InSpine sel c)) ∧
    (∀ c, ValidCoord D c → (c ∈ frontierCoords D sel ↔ InFrontier D sel c)) ∧
    (spineCoords D sel).Nodup ∧ (frontierCoords D sel).Nodup ∧
    2 * sel.length + (frontierCoords D sel).length = (spineCoords D sel).length + 1 := by
  have root (c : Coord) (hv : ValidCoord D c) : Below c ⟨D, 0⟩ :=
    ⟨D - c.height, ancestorCoord_reaches_root hv⟩
  have valid : ValidCoord D ⟨D, 0⟩ := ⟨Nat.le_refl _, Nat.pow_pos (by decide : 0 < 2)⟩
  obtain ⟨s, f, t, count⟩ := scan_correct hc D 0 valid (.inl (rootSpine hc hne))
  have same (x : Coord) : x ∈ (scan sel D 0).tips ↔ x ∈ sel := by
    rw [t.2]
    exact ⟨And.right, fun m => ⟨root x ⟨Nat.le_of_lt (hc.1 x m).1, (hc.1 x m).2⟩, m⟩⟩
  have lengthEq := equalLengths t.1 (canonicalCut_nodup hc) same
  rw [lengthEq] at count
  exact ⟨fun c hv => (s.2 c).trans (and_iff_right (root c hv)),
    fun c hv => (f.2 c).trans (and_iff_right (root c hv)), s.1, f.1, count⟩

example :
    let sel : List Coord := [⟨0, 0⟩, ⟨1, 2⟩, ⟨0, 6⟩]
    sel.length = 3 ∧ (spineCoords 3 sel).length = 8 ∧ (frontierCoords 3 sel).length = 3 := by
  decide

end PqSliceAlgebra.Slice
