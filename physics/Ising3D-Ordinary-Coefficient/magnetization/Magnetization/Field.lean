import Magnetization.Radius

/-!
# From a susceptibility estimate to a field response

The last step of Appendix A can be done by a derivative comparison. Adding
`2 h^(1/5)` to the target rate compensates for differentiating the logarithm.
This avoids an improper integral at the zero-field endpoint.
-/

namespace Magnetization

open Filter Topology

noncomputable section

private def barrier (h : ℝ) : ℝ :=
  h ^ ((1 : ℝ) / 5) * ((1 - Real.log h) ^ ((2 : ℝ) / 5) + 2)

private theorem barrier_bounds {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ barrier h ∧ barrier h ≤ 3 * fieldRate h := by
  have hp := hh.1
  have hl : 1 ≤ 1 - Real.log h := by linarith [Real.log_nonpos hp.le hh.2]
  have hpow := Real.one_le_rpow hl (show (0 : ℝ) ≤ 2 / 5 by norm_num)
  rw [barrier, fieldRate, Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp]
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · rw [mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem barrier_deriv {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    DifferentiableAt ℝ barrier h ∧ fieldRate h ≤ 5 * h * deriv barrier h := by
  have hp := hh.1
  have hl : 1 ≤ 1 - Real.log h := by linarith [Real.log_nonpos hp.le hh.2]
  have hm := Real.rpow_le_one_of_one_le_of_nonpos hl (show (2 : ℝ) / 5 - 1 ≤ 0 by norm_num)
  have hd := (Real.hasDerivAt_rpow_const (x := h) (p := (1:ℝ)/5) (.inl hp.ne')).mul
    ((((Real.hasDerivAt_log hp.ne').const_sub 1).rpow_const (p := (2:ℝ)/5)
      (.inl (show 1 - Real.log h ≠ 0 by linarith))).add_const 2)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show deriv barrier h = _ from hd.deriv, fieldRate,
    Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.rpow_sub_one hp.ne']
  have hnn : 0 ≤ h ^ ((1 : ℝ) / 5) := by positivity
  calc
    _ ≤ h ^ ((1 : ℝ) / 5) * ((1 - Real.log h) ^ ((2 : ℝ) / 5) + 2 -
        2 * (1 - Real.log h) ^ ((2 : ℝ) / 5 - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnn
    _ = _ := by field_simp; ring

/-- Integrate the optimized bound for `h f'(h)` up to an absolute factor of 15.
Only the right-hand limit at zero is needed. -/
theorem response_of_deriv_bound {f : ℝ → ℝ} {m D : ℝ} (hD : 0 ≤ D)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 m))
    (hd : ∀ h ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ f h)
    (hb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, h * deriv f h ≤ D * fieldRate h)
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    f h - m ≤ 15 * D * fieldRate h := by
  let g : ℝ → ℝ := fun x => 5 * D * barrier x - f x
  have hg (x : ℝ) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
      HasDerivAt g (5 * D * deriv barrier x - deriv f x) x :=
    (((barrier_deriv hx).1.hasDerivAt).const_mul (5 * D)).sub (hd x hx).hasDerivAt
  have mono : MonotoneOn g (Set.Ioc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg x hx').deriv, sub_nonneg]
      apply le_of_mul_le_mul_left _ hx'.1
      refine (hb x hx').trans ?_
      calc
        _ ≤ D * (5 * x * deriv barrier x) :=
          mul_le_mul_of_nonneg_left (barrier_deriv hx').2 hD
        _ = _ := by ring
  have hl : f h - 5 * D * barrier h ≤ m := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT hh.1] with t ht
    have ht' := Set.Ioc_subset_Ioc_right hh.2 ht
    have hmono := mono ht' hh ht.2
    have hnn := mul_nonneg (show 0 ≤ 5 * D by positivity) (barrier_bounds ht').1
    unfold g at hmono
    linarith
  have hupper := mul_le_mul_of_nonneg_left (barrier_bounds hh).2 (show 0 ≤ 5 * D by positivity)
  linarith

/-- The short- and long-connection estimate for each integer radius implies
the uniform response estimate, with a constant independent of the coupling. -/
theorem field_response {f : ℝ → ℝ} {m C : ℝ} (hC : 0 ≤ C)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 m))
    (hd : ∀ h ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ f h)
    (hb : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ R : ℕ, 0 < R →
      h * deriv f h ≤ C * (h * (R : ℝ) ^ 2 + Real.sqrt (Real.log (Real.exp 1 * R) / R)))
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    f h - m ≤ 120 * C * fieldRate h := by
  rw [show 120 * C = 15 * (C * 8) by ring]
  refine response_of_deriv_bound (by positivity) hlim hd ?_ hh
  intro t ht
  obtain ⟨R, hR, hopt⟩ := radius_bound ht
  rw [mul_assoc]
  exact (hb t ht R hR).trans (mul_le_mul_of_nonneg_left hopt hC)

end
end Magnetization
