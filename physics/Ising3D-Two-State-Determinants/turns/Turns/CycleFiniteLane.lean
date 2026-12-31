import Turns.CycleFiniteKronecker
import Turns.PressurePackedLane

/-!
# Checking simultaneous divisibility by three in binary lanes

Divisibility of the packed integer alone does not suffice. The additional
mask test on its quotient guarantees that multiplication by three cannot
carry out of any digit. A range check covers all digits beyond the mask.
-/

namespace Turns.CycleFinite
open Polynomial
open Turns.Pressure.Packed (copies testBit_copies)

/-- Test an integer composed of at most `2^n` lanes with `w` bits each.
The high two bits of each lane of the quotient must vanish. -/
def maskCheck (w n A : ℕ) : Bool :=
  let D := Nat.div A 3
  Nat.beq (Nat.mul D 3) A &&
    Nat.beq (D >>> (w * 2^n)) 0 &&
    Nat.beq (D &&& copies w (3 <<< (w-2)) n) 0

private theorem digit_bound {w n D : ℕ} (hw : 2 ≤ w)
    (hm : D &&& copies w (3 <<< (w-2)) n = 0) {i : ℕ} (hi : i < 2^n) :
    3 * (D / (2 ^ w) ^ i % 2 ^ w) < 2 ^ w := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, w = r + 2 := ⟨w - 2, by omega⟩
  subst w
  rw [Nat.add_sub_cancel] at hm
  have ha : 3 <<< r < 2 ^ (r+2) := by
    have := Nat.two_pow_pos r
    rw [Nat.shiftLeft_eq, pow_add]
    omega
  let d := D / (2 ^ (r+2)) ^ i % 2 ^ (r+2)
  have hz (j : ℕ) (hj : j < 2) : d.testBit (r+j) = false := by
    have hj' : r+j < r+2 := by omega
    have h3 : (3 : ℕ).testBit j = true := by
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> decide
    have h := congrArg (fun b : ℕ => b.testBit ((r+2)*i+(r+j))) hm
    rw [Nat.testBit_and, testBit_copies _ _ _ _ _ ha hi hj', Nat.testBit_shiftLeft,
        Nat.add_sub_cancel_left, h3] at h
    simpa [d, ← pow_mul, ← Nat.shiftRight_eq_div_pow, hj'] using h
  have h₁ : d < 2 ^ (r+1) := by
    by_contra! h
    exact Bool.false_ne_true ((hz 1 (by decide)).symm.trans
      (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
        (Nat.mod_lt _ (Nat.two_pow_pos _))))
  have h₀ : d < 2 ^ r := by
    by_contra! h
    exact Bool.false_ne_true ((hz 0 (by decide)).symm.trans
      (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h h₁))
  change 3 * d < 2 ^ (r+2)
  rw [pow_add]
  omega

private theorem digits_witness {B D m : ℕ} (hB : 0 < B) (hD : D < B ^ m)
    (h : ∀ i < m, 3 * (D / B ^ i % B) < B) :
    ∃ q : Polynomial ℕ, q.eval B = D ∧ ∀ i, 3 * q.coeff i < B := by
  induction m generalizing D with
  | zero =>
    have h₀ : D = 0 := by simpa using hD
    exact ⟨0, by simp [h₀], by simp [hB]⟩
  | succ m ih =>
    have hdiv : D / B < B ^ m := (Nat.div_lt_iff_lt_mul hB).mpr (by rwa [← pow_succ])
    have hshift (i : ℕ) (hi : i < m) : 3 * (D / B / B ^ i % B) < B := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h _ (Nat.succ_lt_succ hi)
    obtain ⟨p,he,hp⟩ := ih hdiv hshift
    refine ⟨C (D % B) + X * p, ?_, ?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, he, Nat.mod_add_div]
    intro i
    cases i with
    | zero => simpa using h 0 (Nat.succ_pos m)
    | succ i => simpa using hp i

/-- The integer check yields an actual factorization in the polynomial semiring. -/
theorem three_dvd_of_mask {p : Polynomial ℕ} {w n : ℕ} (hw : 2 ≤ w)
    (hp : ∀ i, p.coeff i < 2 ^ w) (hm : maskCheck w n (p.eval (2^w)) = true) :
    ∃ q : Polynomial ℕ, p = 3 * q := by
  simp only [maskCheck, Bool.and_eq_true, Nat.beq_eq, Nat.shiftRight_eq_div_pow] at hm
  obtain ⟨⟨he,hl⟩,hm⟩ := hm
  have hl := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (show _ < 1 from Nat.lt_one_iff.mpr hl)
  rw [Nat.one_mul, pow_mul] at hl
  obtain ⟨q,hq,hc⟩ := digits_witness (Nat.two_pow_pos w) hl
    (fun _ hi => digit_bound hw hm hi)
  refine ⟨q, eq_of_eval_of_coeff_lt hp ?_ ?_⟩
  · intro i
    rw [← show (C (3 : ℕ) : Polynomial ℕ) = 3 by simp, coeff_C_mul]
    exact hc i
  · rw [← show (C (3 : ℕ) : Polynomial ℕ) = 3 by simp, eval_mul, eval_C, hq, mul_comm]
    exact he.symm

end Turns.CycleFinite
