import Turns.ReversalDecayUltra

/-!
# Uniform bounds after clearing logarithm denominators

The power of the logarithm accounting for the loss may depend both on
the parameter monomial and on the coefficient of the expansion variable.
-/

namespace Turns.Decay
open Filter IsUltrametricDist Topology

variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem uniform_log_bound (h₃ : ‖(3:K)‖ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hs : r < 1) {x : ι → ℕ → K} {m : ι → ℕ}
    (hm : Tendsto m cofinite atTop)
    (hx : ∀ᶠ i in cofinite, ∀ n, ∃ j : ℕ, 0 < j ∧ j ≤ m i ∧
      ‖(3:K) * j * x i n‖ ≤ r^(m i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖x i n‖ < ε := by
  intro ε he
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one he hs
  obtain ⟨N,hN⟩ := paid_denominator h₃ hr hs d
  filter_upwards [hx,hm.eventually (eventually_ge_atTop N)] with i hi hmi
  intro n
  obtain ⟨j,hj,hjm,h⟩ := hi n
  rw [norm_mul] at h
  have hb := h.trans (hN (m i) hmi j hj hjm)
  rw [mul_comm (r^d)] at hb
  have hp : 0 < ‖(3:K) * j‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hj.ne'))
  exact (le_of_mul_le_mul_left hb hp).trans_lt hd

/-- An independent parameter y replaces the square of the original scale.
No square root of y needs to be chosen. -/
theorem scaled_pressure_even (Q : K) {y : K} (hy : ‖y‖ < 1) (h₃ : ‖(3:K)‖ < 1) :
    Tendsto (fun n : ℕ => Q * (Pressure.coeff (2*n) : K) * y^n) atTop (𝓝 0) := by
  let x (i _n : ℕ) := (2 : K) * (Pressure.coeff (2*i) : K) * y^i
  have hm : Tendsto (fun i : ℕ => i) cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]; exact tendsto_id
  have hx : ∀ᶠ i in cofinite, ∀ n, ∃ j : ℕ, 0 < j ∧ j ≤ i ∧
      ‖(3:K) * j * x i n‖ ≤ ‖y‖ ^ i := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop 0] with i hi
    intro n
    refine ⟨i,hi,le_rfl,?_⟩
    have hc : (↑(2*i : ℕ) : K) * (Pressure.coeff (2*i) : K) = (Pressure.V (2*i) : K) := by
      exact_mod_cast (Pressure.V_cast (2*i)).symm
    have he : (3:K) * ↑i * x i n = (3:K) * (Pressure.V (2*i) : K) * y^i := by
      rw [← hc,Nat.cast_mul,Nat.cast_ofNat]
      unfold x
      ring
    rw [he,norm_mul,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
      ((mul_le_of_le_one_left (norm_nonneg _) h₃.le).trans (norm_intCast_le_one K _))
  have ht : Tendsto (fun i => x i 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hu := uniform_log_bound h₃ (norm_nonneg y) hy hm hx ε he
    rw [Nat.cofinite_eq_atTop] at hu
    filter_upwards [hu] with i hi
    rw [dist_zero_right]
    exact hi 0
  have ht' := ht.const_mul (Q/2)
  rw [mul_zero] at ht'
  convert ht' using 1
  funext i
  unfold x
  ring

end Turns.Decay
