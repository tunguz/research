import Turns.CircuitWeights
import Mathlib.Tactic.Linarith

/-!
# The scale at a denominator prime

The coefficient of degree four has valuation one at three and zero elsewhere.
At three its competition with degree six changes the unique lowest weighted
term precisely between `m = 2` and `m = 3`.
-/

open PowerSeries

namespace Turns.Circuit

/-- The proposed lower bound on the optimal scale for `m = vₚ(λ) > 0`. -/
def threshold (p m : ℕ) : ℚ :=
  if p = 3 then max (((m : ℚ) - 1 / 2) / 4) (((m : ℚ) + 1 / 2) / 6)
  else ((m : ℚ) + 1 / ((p : ℚ) - 1)) / 4

theorem threshold_pos {p m : ℕ} [hp : Fact p.Prime] (hm : 0 < m) :
    0 < threshold p m := by
  have hm' : 0 < (m : ℚ) := Nat.cast_pos.mpr hm
  unfold threshold
  split
  · exact lt_of_lt_of_le (div_pos (add_pos hm' (by norm_num)) (by norm_num)) (le_max_right _ _)
  · have hp' : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    exact div_pos (add_pos hm' (one_div_pos.mpr (sub_pos.mpr hp'))) (by norm_num)

private theorem initial_tail {p d n : ℕ} {F : PowerSeries ℚ} {w e : ℚ}
    (hint : ∀ i, 0 ≤ padicValRat p (coeff i F)) (hw : 0 < w)
    (h : e ≤ (d : ℚ) * w) (hn : d < n) :
    e < (padicValRat p (coeff n F) : ℚ) + n * w := by
  exact lt_of_lt_of_le (h.trans_lt (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hn) hw))
    (le_add_of_nonneg_left (Int.cast_nonneg (hint n)))

/-- The lower degree prevails except at three for the first two denominator orders. -/
def thresholdDegree (p m : ℕ) : ℕ := if p = 3 ∧ m ≤ 2 then 6 else 4

/-- The exact degree and weight of the unique lowest term of the scaled pressure
unit minus one. The ternary thresholds coincide only at the nonintegral order
`m = 5/2`. -/
theorem initial_threshold_degree {p m : ℕ} [hp : Fact p.Prime] (hm : 0 < m)
    {F : PowerSeries ℚ}
    (hlow : ∀ n < 4, coeff n F = 0) (h4 : coeff 4 F = 3)
    (h5 : coeff 5 F = 0) (h6 : coeff 6 F = 22)
    (hint : ∀ n, 0 ≤ padicValRat p (coeff n F)) :
    Initial p F (threshold p m) ((m : ℚ) + 1 / ((p : ℚ) - 1)) (thresholdDegree p m) := by
  have hw := threshold_pos (p := p) hm
  have h4' : coeff 4 F ≠ 0 := by rw [h4]; norm_num
  have hmin (n : ℕ) (hn : coeff n F ≠ 0) : 4 ≤ n := le_of_not_gt fun h => hn (hlow n h)
  by_cases hp3 : p = 3
  · subst p
    have hv4 : padicValRat 3 (coeff 4 F) = 1 := by
      rw [h4]
      exact_mod_cast padicValRat.self Nat.prime_three.one_lt
    have hv6 : padicValRat 3 (coeff 6 F) = 0 := by
      rw [h6, ← Nat.cast_ofNat (n := 22), padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (show ¬3 ∣ (22 : ℕ) by decide), Nat.cast_zero]
    by_cases hsmall : m ≤ 2
    · have hm' : (m : ℚ) ≤ 2 := by exact_mod_cast hsmall
      have heq : threshold 3 m = ((m : ℚ) + 1 / 2) / 6 := by
        rw [threshold, ite_eq_left rfl, max_eq_right]
        linarith
      rw [thresholdDegree, ite_eq_left ⟨rfl, hsmall⟩]
      refine ⟨by rw [h6]; norm_num, ?_, ?_⟩
      · rw [hv6, heq]
        norm_num
        ring
      · intro n hn hn'
        by_cases hn4 : n = 4
        · subst n
          rw [hv4, heq]
          norm_num
          linarith
        · have hn5 : n ≠ 5 := fun h => hn' (h.symm ▸ h5)
          have hlo := hmin n hn'
          refine initial_tail (d := 6) hint hw ?_ (by omega)
          rw [heq]
          norm_num
          linarith
    · have hm' : 3 ≤ (m : ℚ) := by exact_mod_cast (show 3 ≤ m by omega)
      have heq : threshold 3 m = ((m : ℚ) - 1 / 2) / 4 := by
        rw [threshold, ite_eq_left rfl, max_eq_left]
        linarith
      rw [thresholdDegree, ite_eq_right (fun h => hsmall h.2)]
      refine ⟨h4', ?_, ?_⟩
      · rw [hv4, heq]
        norm_num
        ring
      · intro n hn hn'
        have hn5 : n ≠ 5 := fun h => hn' (h.symm ▸ h5)
        have hlo := hmin n hn'
        have hn6 : (6 : ℚ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
        refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left (Int.cast_nonneg (hint n)))
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hn6 hw.le)
        rw [heq]
        norm_num
        linarith
  · have hv4 : padicValRat p (coeff 4 F) = 0 := by
      have hnd : ¬p ∣ 3 := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hp3
      rw [h4, ← Nat.cast_ofNat (n := 3), padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd hnd, Nat.cast_zero]
    rw [thresholdDegree, ite_eq_right (fun h => hp3 h.1)]
    refine ⟨h4', ?_, ?_⟩
    · rw [hv4, threshold, ite_eq_right hp3]
      norm_num
      ring
    · intro n hn hn'
      refine initial_tail hint hw ?_ (lt_of_le_of_ne (hmin n hn') (Ne.symm hn))
      rw [threshold, ite_eq_right hp3, Nat.cast_ofNat]
      exact le_of_eq (by ring)

/-- Existence form for the binomial coefficient estimate. -/
theorem threshold_initial {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {F : PowerSeries ℚ}
    (hlow : ∀ n < 4, coeff n F = 0) (h4 : coeff 4 F = 3)
    (h5 : coeff 5 F = 0) (h6 : coeff 6 F = 22)
    (hint : ∀ n, 0 ≤ padicValRat p (coeff n F)) :
    ∃ d, 0 < d ∧ Initial p F (threshold p m) ((m : ℚ) + 1 / ((p : ℚ) - 1)) d := by
  refine ⟨_, ?_, initial_threshold_degree hm hlow h4 h5 h6 hint⟩
  unfold thresholdDegree
  split <;> decide

end Turns.Circuit
