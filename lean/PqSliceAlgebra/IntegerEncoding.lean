-- SPDX-License-Identifier: MIT-0
import Init

set_option autoImplicit false

namespace PqSliceAlgebra.IntegerEncoding

def limbBase : Nat := 2 ^ 64

private def digits : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => n % limbBase :: digits w (n / limbBase)

private def unsignedValue : List Nat → Nat
  | [] => 0
  | d :: ds => d + limbBase * unsignedValue ds

private theorem digits_spec (w n : Nat) (hn : n < limbBase ^ w) :
    (digits w n).length = w ∧ (∀ d ∈ digits w n, d < 2 ^ 64) ∧
    unsignedValue (digits w n) = n := by
  induction w generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn
    simp [digits, unsignedValue, show n = 0 by omega]
  | succ w ih =>
    rw [Nat.pow_succ] at hn
    have pos : 0 < limbBase := by decide
    obtain ⟨len, small, value⟩ := ih (n / limbBase) ((Nat.div_lt_iff_lt_mul pos).mpr hn)
    rw [digits, List.length_cons, len, unsignedValue, value]
    refine ⟨rfl, ?_, Nat.mod_add_div n limbBase⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | h
    · exact Nat.mod_lt _ pos
    · exact small d h

def encodeSignedLimbs64 (w : Nat) (x : Int) : Option (List Nat) :=
  if 0 < w ∧ -(2 ^ (64 * w - 1) : Int) ≤ x ∧ x < (2 ^ (64 * w - 1) : Int) then
    some (digits w (if x < 0 then x + (2 ^ (64 * w) : Int) else x).toNat)
  else none

def decodeSignedLimbs64 (limbs : List Nat) : Int :=
  let u := (unsignedValue limbs : Int)
  if 0 < limbs.length ∧ u ≥ (2 ^ (64 * limbs.length - 1) : Int) then
    u - 2 ^ (64 * limbs.length)
  else u

private theorem castPower (n : Nat) : (↑(2 ^ n : Nat) : Int) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, Int.pow_succ]
    omega

private theorem doubleHalf (b : Nat) (hb : 0 < b) :
    (2 ^ b : Int) = 2 ^ (b - 1) * 2 := by
  conv => lhs; rw [show b = b - 1 + 1 by omega, Int.pow_succ]

theorem decodeSignedLimbs64_encodeSignedLimbs64 (w : Nat) (x : Int)
    (hw : 0 < w) (hx : -(2 ^ (64 * w - 1) : Int) ≤ x ∧ x < (2 ^ (64 * w - 1) : Int)) :
    ∃ limbs, encodeSignedLimbs64 w x = some limbs ∧ limbs.length = w ∧
      (∀ u ∈ limbs, u < 2 ^ 64) ∧ decodeSignedLimbs64 limbs = x := by
  have scale := doubleHalf (64 * w) (by omega)
  have size : (↑(limbBase ^ w) : Int) = 2 ^ (64 * w) := by
    rw [limbBase, ← Nat.pow_mul, castPower]
  let v := if x < 0 then x + (2 ^ (64 * w) : Int) else x
  have hv : 0 ≤ v ∧ v < ↑(limbBase ^ w) := by
    unfold v
    split <;> omega
  obtain ⟨len, small, value⟩ := digits_spec w v.toNat (by omega)
  unfold encodeSignedLimbs64
  rw [if_pos (And.intro hw hx)]
  refine ⟨digits w v.toNat, rfl, len, small, ?_⟩
  unfold decodeSignedLimbs64
  rw [len, value, Int.toNat_of_nonneg hv.1]
  dsimp only
  by_cases neg : x < 0
  · rw [show v = x + (2 ^ (64 * w) : Int) from if_pos neg, if_pos (by omega)]
    omega
  · rw [show v = x from if_neg neg, if_neg (by omega)]

theorem encodeSignedLimbs64_none_of_out_of_range (w : Nat) (x : Int)
    (hout : w = 0 ∨ x < -(2 ^ (64 * w - 1) : Int) ∨ (2 ^ (64 * w - 1) : Int) ≤ x) :
    encodeSignedLimbs64 w x = none := by
  unfold encodeSignedLimbs64
  split
  · omega
  · rfl

def centerLiftMod (val : Int) (p : Nat) : Int :=
  let v := ((val % (p : Int)) + (p : Int)) % (p : Int)
  if v > ↑(p / 2) then v - (p : Int) else v

private theorem centerResidue (x : Int) (p : Nat) :
    centerLiftMod x p = if x % (p : Int) > ↑(p / 2) then x % (p : Int) - p else x % p := by
  unfold centerLiftMod
  rw [Int.add_emod_right, Int.emod_emod]

theorem centerLiftMod_recovers_signed_range (b p : Nat) (x : Int)
    (hb : 0 < b) (hodd : p % 2 = 1) (hp : 2 ^ b < p)
    (hx : -(2 ^ (b - 1) : Int) ≤ x ∧ x < (2 ^ (b - 1) : Int)) :
    centerLiftMod x p = x := by
  have scale := doubleHalf b hb
  have large : (2 ^ b : Int) < (p : Int) := by
    rw [← castPower]
    omega
  rw [centerResidue]
  by_cases neg : x < 0
  · have eq : x % (p : Int) = x + p := by
      exact (Int.add_emod_right x p).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
    rw [eq, if_pos (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega), if_neg (by omega)]

theorem centerLiftMod_neg_endpoint_fails_of_le (b p : Nat)
    (hb : 0 < b) (hp : 0 < p) (hle : p ≤ 2 ^ b) :
    centerLiftMod (-(2 ^ (b - 1) : Int)) p ≠ -(2 ^ (b - 1) : Int) := by
  have scale := doubleHalf b hb
  have small : (p : Int) ≤ 2 ^ b := by
    rw [← castPower]
    omega
  rw [centerResidue]
  have halfPos : 0 < (2 ^ (b - 1) : Int) := by
    rw [← castPower]
    have h : 0 < (2 ^ (b - 1) : Nat) := Nat.pow_pos (by decide)
    omega
  have pos := Int.emod_nonneg (-(2 ^ (b - 1) : Int)) (by omega : (p : Int) ≠ 0)
  split <;> omega

example : centerLiftMod (-8) 17 = -8 := by decide
example : centerLiftMod (-8) 16 = 8 := by decide
example : centerLiftMod (-8) 13 = 5 := by decide

end PqSliceAlgebra.IntegerEncoding
