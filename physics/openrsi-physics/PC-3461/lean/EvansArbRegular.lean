import EvansConstruct

/-! Identify the Volterra solution used by the transfer with a smooth
one-sided solution at the horizon. The value at t=0 is the continuous
extension of precisely this solution, leaving all positive times fixed. -/
open Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace PC3461.Evans.Arb
open Volterra Horizon

private theorem error_equation (p : PolynomialInput .inner) (s : Rate)
    {Y : ℝ → Horizon.Jet}
    (hd : ∀ t : J, t.val < 1 → HasDerivAt Y
      ((1/speed .inner t) • rhs (generator .inner s) (p.trial s).f
        (p.trial s).C t (Y t.val)) t.val) :
    (innerSystem s).Equation 130 (Y - p.T s) (poly (p.R s)) := by
  apply (innerSystem s).eq_iff.mpr
  intro t ht
  let u : J := ⟨t,ht.1,ht.2.le⟩
  have hv : 0 < speed .inner u := mul_pos radius_pos (pow_pos ht.1 2)
  have hr := p.hR s u ht.2
  have hT : speed .inner u • deriv (p.T s) t =
      rhs (generator .inner s) (p.trial s).f (p.trial s).C u (p.T s t)
        - t^131 • divided (p.trial s).f (p.R s) u := by
    change speed .inner u • deriv (p.T s) u.val =
      rhs (generator .inner s) (fun x => f .inner s x.val) (C .inner s) u (p.T s u.val)
        - u.val^(index .inner+2) • divided (fun x => f .inner s x.val) (p.R s) u
    rw [← hr, sub_sub_cancel]
  refine ((hd u ht.2).sub (p.hT s t).hasDerivAt).congr_deriv ?_
  rw [Irregular.forcingTerm, ← add_assoc]
  change (1/speed .inner u) • rhs (generator .inner s) (p.trial s).f
      (p.trial s).C u (Y t) - deriv (p.T s) t =
    (1/speed .inner u) • (rhs (generator .inner s) (p.trial s).f
      (p.trial s).C u (Y t - p.T s t) + t^131 • divided (p.trial s).f (p.R s) u)
  apply smul_right_injective Horizon.Jet hv.ne'
  dsimp only
  rw [smul_sub, smul_smul, mul_one_div_cancel hv.ne', one_smul,
    smul_smul, mul_one_div_cancel hv.ne', one_smul, hT]
  simp only [rhs, map_sub]
  module

/-- Smoothness to every order for the solution whose value at one is
the exact initial data used by the ordinary transfer panels. -/
theorem PolynomialInput.regular (p : PolynomialInput .inner) (h : PF p.T) (s : Rate) :
    ∃ Y : ℝ → Horizon.Jet, Y 0 = p.T s 0 ∧ Y 1 = (p.trial s).endValue ∧
      ContDiffOn ℝ ∞ Y (Ico 0 1) ∧
      Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (p.T s 0)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - p.T s t.val‖ ≤ t.val^130 * (p.trial s).width) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/speed .inner t) • rhs (generator .inner s) (p.trial s).f
          (p.trial s).C t (Y t.val)) t.val) := by
  obtain ⟨Z,h1,h0,hc,hb,hd⟩ := (p.trial s).solution
  let Y (t : ℝ) := if t = 0 then p.T s 0 else Z t
  have hy : Y 0 = p.T s 0 := by simp [Y]
  have he (t : ℝ) (ht : 0 < t) : Y t = Z t := ite_eq_right ht.ne'
  have hdiff (t : J) (ht : t.val < 1) : HasDerivAt Y
      ((1/speed .inner t) • rhs (generator .inner s) (p.trial s).f
        (p.trial s).C t (Y t.val)) t.val := by
    rw [he _ t.property.1]
    refine (hd t ht).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds t.property.1] with x hx using he x hx
  have bound (t : J) : ‖Y t.val - p.T s t.val‖ ≤ t.val^130 * (p.trial s).width := by
    rw [he _ t.property.1]
    exact hb t
  have ho : Irregular.Order 130 (Y - p.T s) := by
    refine ⟨|(p.trial s).width|,abs_nonneg _,fun t ht => ?_⟩
    apply (bound ⟨t,ht.1,ht.2.le⟩).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht.1.le 130)
  have herr := (innerSystem s).smooth le_rfl (error_equation p s hdiff)
    (finite_poly (p.R s)) ho (by simp [hy])
  refine ⟨Y,hy,(he _ zero_lt_one).trans h1,?_,?_,?_,bound,hdiff⟩
  · exact (herr.add (h.at_rate s).smooth.contDiffOn).congr
      (fun t _ => by simp)
  · exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (he t ht).symm)
  · exact hc.congr (fun t => (he _ t.property.1).symm)

#print axioms PolynomialInput.regular
end PC3461.Evans.Arb
