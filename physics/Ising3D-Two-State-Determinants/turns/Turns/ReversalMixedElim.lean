import Turns.ReversalMixedForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite contradiction on both mixed branches

The calculation works in every field of characteristic three. It uses
a two-variable Bézout identity after eliminating the square of K. Only
one power of the last coordinate is required.
-/
namespace Turns.ReversalMixed

variable {k : Type*} [Field k] [CharP k 3]

private lemma three : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3

private lemma two : (2 : k) ≠ 0 := by
  simpa using (CharP.cast_eq_zero_iff k 3 2).not.mpr (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
private theorem certificate (x y : k)
    (h4 : -(x*y+y^2+y^3)^2-x^4-x^3*y-y^3 = 0)
    (h5 : -(x*y+y^2+y^3)^2*(x+y)+(x*y+y^2+y^3)*(x^3+y^3)+(x+y)*(x^4-y^4) = 0)
    (h7 : (x*y+y^2+y^3)^3*(x+y)-(x*y+y^2+y^3)^2*(x^3+y^3)-y^3 = 0) :
    y = 0 := by
  apply (pow_eq_zero_iff (show 11 ≠ 0 by decide)).mp
  have h3 := three (k := k)
  linear_combination
    (x^7 + x^6 + x^5*y^3 - x^5*y - x^4*y^4 + x^4*y^3 - x^4*y^2 - x^4 - x^3*y^5 + x^3*y^4 -
      x^3*y^3 - x^3*y^2 + x^3 - x^2*y^4 - x^2*y + x^2 + x*y^7 + x*y^5 + x*y^3 - x*y - y^8 + y^7
      + y^5 - y^4 - y^3 - y^2) * h4
    + (x^6 - x^5*y + x^5 + x^4*y^2 + x^4*y + x^3*y^4 - x^3*y^2 - x^3 + x^2*y^4 + x^2*y^3 +
      x^2*y^2 + x^2*y + x^2 + x*y^5 - x*y^3 + x*y + x + y^5 + y^3 + y^2 + y) * h5
    + (x^4 - x^3*y - x^3 + x^2*y^2 - x^2 - x*y^3 - x*y^2 + x*y - y^4 + y^3 + y^2) * h7
    - (-x^9*y^2 + x^9*y - 2*x^8*y^4 - x^8*y^3 + x^8*y^2 - x^7*y^6 + x^7*y^5 - x^7*y^3 + x^7*y^2
      + x^6*y^7 + 2*x^6*y^6 - 2*x^6*y^5 + x^6*y^2 + x^6*y - 3*x^5*y^7 - 2*x^5*y^6 - x^5*y^5 +
      2*x^5*y^3 + x^5*y^2 + x^5*y - x^4*y^9 - 2*x^4*y^8 - 5*x^4*y^7 - 4*x^4*y^6 + x^4*y^2 -
      6*x^3*y^9 - 8*x^3*y^8 + x^3*y^6 - 2*x^3*y^5 - 2*x^3*y^4 - x^3*y^3 - 4*x^2*y^11 -
      8*x^2*y^10 - 2*x^2*y^9 + 5*x^2*y^8 + x^2*y^7 - 4*x^2*y^6 - 4*x^2*y^5 - x^2*y^4 - x*y^13 -
      3*x*y^12 - 2*x*y^11 + x*y^10 + x*y^9 - 2*x*y^8 - 2*x*y^7 - x*y^6 - y^10 + y^7) * h3

omit [CharP k 3] in
lemma zero_of_first_three (K r l : k) (h2 : A 2 K r l = 0)
    (h3 : A 3 K r l = 0) (h4 : A 4 K r l = 0) : K = 0 ∧ r = 0 ∧ l = 0 := by
  have hl : l = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h3
  subst l
  simp [A] at h2
  subst K
  simpa [A] using h4

theorem unit_rows (K r l : k) (h3 : A 3 K r l = 2 * A 2 K r l)
    (h4 : A 4 K r l = 2 * A 2 K r l) (h5 : A 5 K r l = 0)
    (h7 : A 7 K r l = 2 * A 2 K r l) : K = 0 ∧ r = 0 ∧ l = 0 := by
  have hk : K^2 = r*l+l^2+l^3 := by
    simp only [A] at h3
    have hchar := three (k := k)
    linear_combination -h3 + (K^2-r*l-l^2)*hchar
  have hl : l = 0 := by
    rw [← h3] at h4 h7
    simp only [A, show K^6 = (K^2)^3 by ring, show K^4 = (K^2)^2 by ring, hk] at h4 h5 h7
    exact certificate r l (sub_eq_zero.mpr h4) h5 (sub_eq_zero.mpr h7)
  apply zero_of_first_three
  · exact (mul_eq_zero.mp (h3.symm.trans (by simp [A, hl]))).resolve_left two
  · simp [A, hl]
  · rw [h4, ← h3]; simp [A, hl]

lemma zero_rows (K r l : k) (h3 : A 3 K r l = 0) (h4 : A 4 K r l = 0)
    (h7 : A 7 K r l = 0) : K = 0 ∧ r = 0 ∧ l = 0 := by
  apply zero_of_first_three _ _ _ _ h3 h4
  have hl : l = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp h3
  subst l
  simp only [A, mul_zero, zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero] at h4 h7
  have hp : K^4 * r * (K^2 - r^2) = 0 := by linear_combination h7
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hk := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp h
      simp [A, hk]
    · have hk : K = 0 := by simpa [h] using h4
      simp [A, hk]
  have hr : r^4 = 0 := by
    apply (mul_eq_zero.mp (show 2*r^4 = 0 by
      linear_combination -h4 - (K^2+r^2)*h)).resolve_left two
  have hr' := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hr
  have hk : K = 0 := by simpa [hr'] using h4
  simp [A, hk]

/-- The scale on the right hand sides may be any residue. -/
theorem scaled_rows (K r l t : k) (h3 : A 3 K r l = 2 * A 2 K r l * t)
    (h4 : A 4 K r l = 2 * A 2 K r l * t^2) (h5 : A 5 K r l = 0)
    (h7 : A 7 K r l = 2 * A 2 K r l * t^5) : K = 0 ∧ r = 0 ∧ l = 0 := by
  by_cases ht : t = 0
  · subst t
    exact zero_rows K r l (by simpa using h3) (by simpa using h4) (by simpa using h7)
  have h : t⁻¹*K = 0 ∧ t⁻¹*r = 0 ∧ t⁻¹*l = 0 := by
    apply unit_rows
    · rw [A_scale, A_scale, h3]
      field_simp
    · rw [A_scale, A_scale, h4]
      field_simp
    · rw [A_scale, h5, mul_zero]
    · rw [A_scale, A_scale, h7]
      field_simp
  simpa [ht] using h

end Turns.ReversalMixed
