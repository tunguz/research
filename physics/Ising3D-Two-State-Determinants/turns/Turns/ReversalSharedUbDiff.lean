import Turns.PressureResidues
import Turns.Leading
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Sixth differences in the chart with unit `ub`

The pressure data needed for this version stop at degree twenty. The two
sextics at orders eighteen and twenty have different constant terms as
polynomials in D and are congruent in every other term modulo three.
The first sextic dominates automatically when the coordinates have
different norms.
-/

namespace Turns.Reversal.Ub

open IsUltrametricDist

variable {K : Type*} [NormedField K]

def six (D : K) (P : ℕ → K) (k : ℕ) : K :=
  D ^ 6 * P k - 6 * D ^ 5 * P (k+1) + 15 * D ^ 4 * P (k+2)
  - 20 * D ^ 3 * P (k+3) + 15 * D ^ 2 * P (k+4)
  - 6 * D * P (k+5) + P (k+6)

/-- The index `k` corresponds to the difference ending at order `16 + 2*k`.
In these coordinates P 0 denotes the fourth moment. -/
def Matches (P : ℕ → K) (y : K) : Prop :=
  ∀ k, P k = P 0 * y ^ k * (Pressure.z (2*k+4) : K)

def poly (D y : K) (z : ℕ → ℤ) : K :=
  (z 0 : K) * D ^ 6 * y ^ 0 + ((-6 * z 1 : ℤ) : K) * D ^ 5 * y ^ 1 +
  ((15 * z 2 : ℤ) : K) * D ^ 4 * y ^ 2 + ((-20 * z 3 : ℤ) : K) * D ^ 3 * y ^ 3 +
  ((15 * z 4 : ℤ) : K) * D ^ 2 * y ^ 4 + ((-6 * z 5 : ℤ) : K) * D ^ 1 * y ^ 5 +
  (z 6 : K) * D ^ 0 * y ^ 6

noncomputable def W (D y : K) (k : ℕ) : K :=
  poly D y (fun j => Pressure.z (2*(k+j)+4))

theorem Matches.difference {P : ℕ → K} {y : K} (h : Matches P y) (D : K) (k : ℕ) :
    six D P k = P 0 * y ^ k * W D y k := by
  unfold six
  rw [h k, h (k + 1), h (k + 2), h (k + 3), h (k + 4), h (k + 5), h (k + 6)]
  simp only [W, poly, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, add_zero]
  ring

variable [IsUltrametricDist K]

lemma add_le {x y : K} {a : ℝ} (h : ‖x‖ ≤ a) (h' : ‖y‖ ≤ a) : ‖x + y‖ ≤ a :=
  (norm_add_le_max x y).trans (max_le h h')

lemma add_lt {x y : K} {a : ℝ} (h : ‖x‖ < a) (h' : ‖y‖ < a) : ‖x + y‖ < a :=
  (norm_add_le_max x y).trans_lt (max_lt h h')

lemma sub_lt {x y : K} {a : ℝ} (h : ‖x‖ < a) (h' : ‖y‖ < a) : ‖x - y‖ < a := by
  rw [sub_eq_add_neg]
  exact add_lt h (by rwa [norm_neg])

lemma of_sub_lt {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  calc
    ‖x‖ = ‖x - y + y‖ := by rw [sub_add_cancel]
    _ = _ := (norm_add_eq_max_of_norm_ne_norm h.ne).trans (max_eq_right h.le)

lemma of_sub_le {x y : K} {a : ℝ} (h : ‖x - y‖ ≤ a) (h' : ‖y‖ ≤ a) : ‖x‖ ≤ a := by
  simpa only [sub_add_cancel] using add_le h h'

lemma norm_mod_zero (h₃ : ‖(3 : K)‖ < 1) {m : ℤ} (hm : 3 ∣ m) :
    ‖(m : K)‖ < 1 := by
  obtain ⟨n,rfl⟩ := hm
  rw [Int.cast_mul, Int.cast_ofNat, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K n)).trans_lt h₃

lemma norm_unit (h₃ : ‖(3 : K)‖ < 1) {m : ℤ} (hm : ¬ 3 ∣ m) :
    ‖(m : K)‖ = 1 := by
  have h : 3 ∣ m - 1 ∨ 3 ∣ m - -1 := by omega
  rcases h with h | h
  · have hu := norm_mod_zero h₃ h
    rw [Int.cast_sub, Int.cast_one] at hu
    exact (of_sub_lt (by rwa [norm_one] : ‖(m : K) - 1‖ < ‖(1 : K)‖)).trans norm_one
  · have hu := norm_mod_zero h₃ h
    rw [Int.cast_sub, Int.cast_neg, Int.cast_one] at hu
    simpa only [norm_neg, norm_one] using (of_sub_lt
      (by rwa [norm_neg, norm_one] : ‖(m : K) - -1‖ < ‖(-1 : K)‖))

variable {D y : K}

lemma monomial_le (D y : K) (z : ℤ) {i j : ℕ} (h : i+j=6) :
    ‖(z : K) * D ^ i * y ^ j‖ ≤ (max ‖D‖ ‖y‖)^6 := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← h, pow_add]
  have hd := mul_le_of_le_one_left (pow_nonneg (norm_nonneg D) i) (norm_intCast_le_one K z)
  exact mul_le_mul (hd.trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _))
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
    (by positivity) (by positivity)

theorem norm_W (D y : K) (k : ℕ) : ‖W D y k‖ ≤ (max ‖D‖ ‖y‖)^6 := by
  unfold W poly
  repeat' first | apply add_le | exact monomial_le _ _ _ (by decide)

lemma monomial_lt_left (z : ℤ) {i j : ℕ} (h : i+j=6) (hj : 0 < j) (hy : ‖y‖ < ‖D‖) :
    ‖(z : K) * D^i * y^j‖ < ‖D‖^6 := by
  have hD := (norm_nonneg _).trans_lt hy
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← h, pow_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
      (pow_nonneg (norm_nonneg D) i) (norm_intCast_le_one K z)) (by positivity)).trans_lt
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hy (norm_nonneg _) hj.ne') (by positivity))

lemma monomial_lt_right (z : ℤ) {i j : ℕ} (h : i+j=6) (hi : 0 < i) (hd : ‖D‖ < ‖y‖) :
    ‖(z : K) * D^i * y^j‖ < ‖y‖^6 := by
  rw [mul_right_comm]
  exact monomial_lt_left z ((Nat.add_comm j i).trans h) hi hd

lemma monomial_lt_mod (h₃ : ‖(3 : K)‖ < 1) {z : ℤ} (hz : 3 ∣ z)
    {i j : ℕ} (h : i+j=6) (hd : ‖D‖ ≤ ‖y‖) (hy : 0 < ‖y‖) :
    ‖(z : K) * D^i * y^j‖ < ‖y‖^6 := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ← h, pow_add]
  exact mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd i)
       (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (by positivity) (norm_mod_zero h₃ hz)))
    (by positivity)

private lemma left (h₃ : ‖(3 : K)‖ < 1) (hy : ‖y‖ < ‖D‖) :
    ‖W D y 1‖ = ‖D‖^6 := by
  let z (j : ℕ) := Pressure.z (2*(1+j)+4)
  have hz : ‖(z 0 : K) * D^6 * y^0‖ = ‖D‖^6 := by
    rw [norm_mul, norm_mul, norm_pow, pow_zero, norm_one, mul_one, norm_unit h₃, one_mul]
    unfold z
    rw [Pressure.z_table_le_twenty _ (by decide)]
    decide
  refine (of_sub_lt ?_).trans hz
  rw [hz]
  change ‖poly D y z - _‖ < _
  unfold poly
  repeat' rw [add_sub_right_comm]
  rw [sub_self, zero_add]
  repeat' first | apply add_lt | exact monomial_lt_left _ (by decide) (by decide) hy

private lemma right (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < ‖y‖) :
    ‖W D y 1‖ = ‖y‖^6 := by
  let z (j : ℕ) := Pressure.z (2*(1+j)+4)
  have hz : ‖(z 6 : K) * D^0 * y^6‖ = ‖y‖^6 := by
    rw [pow_zero, mul_one, norm_mul, norm_pow, norm_unit h₃, one_mul]
    unfold z
    rw [Pressure.z_table_le_twenty _ (by decide)]
    decide
  refine (of_sub_lt ?_).trans hz
  rw [hz]
  change ‖poly D y z - _‖ < _
  rw [poly, add_sub_cancel_right]
  repeat' first | apply add_lt | exact monomial_lt_right _ (by decide) (by decide) hd

theorem difference_norm (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ ≤ ‖y‖) (hy : 0 < ‖y‖) :
    ‖W D y 2 - W D y 1‖ = ‖y‖^6 := by
  let z (j : ℕ) := Pressure.z (2*(2+j)+4) - Pressure.z (2*(1+j)+4)
  have he : W D y 2 - W D y 1 = poly D y z := by
    simp only [W,poly,z,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_ofNat]
    ring
  have hz : ‖(z 6 : K) * D^0 * y^6‖ = ‖y‖^6 := by
    rw [pow_zero, mul_one, norm_mul, norm_pow, norm_unit h₃, one_mul]
    unfold z
    rw [Pressure.z_table_le_twenty _ (by decide), Pressure.z_table_le_twenty _ (by decide)]
    decide
  refine (of_sub_lt ?_).trans hz
  rw [hz, he, poly, add_sub_cancel_right]
  repeat' first
    | apply add_lt
    | refine monomial_lt_mod h₃ ?_ (by decide) hd hy
      unfold z
      rw [Pressure.z_table_le_twenty _ (by decide), Pressure.z_table_le_twenty _ (by decide)]
      decide

theorem dominant (h₃ : ‖(3 : K)‖ < 1) (hd : ‖D‖ < 1) (hy : 0 < ‖y‖) :
    ‖W D y 1‖ = (max ‖D‖ ‖y‖)^6 ∨
    ‖W D y 2‖ = (max ‖D‖ ‖y‖)^6 ∧ ‖y‖ < 1 := by
  rcases lt_trichotomy ‖D‖ ‖y‖ with h|h|h
  · left
    rw [max_eq_right h.le]
    exact right h₃ h
  · have hm := difference_norm h₃ h.le hy
    rcases (norm_W D y 1).eq_or_lt with he | he
    · exact .inl he
    right
    refine ⟨(norm_W D y 2).antisymm ?_, h ▸ hd⟩
    by_contra! hl
    rw [max_eq_right h.le] at he hl
    exact hm.not_lt (sub_lt hl he)
  · left
    rw [max_eq_left h.le]
    exact left h₃ h

end Turns.Reversal.Ub
