import NegativeSystem
import NegativeTwist

/- The original matrix equations imply the regular negative-sign
boundary system. Neither the base curvature nor the two rotation
inequalities are extra hypotheses. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.Negative
open PositiveReduction PositiveTwist

variable {a b Λ c k K x : ℝ} {d : OrbitData} {G P : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

theorem System.base_pos {Q : ℝ → ℝ} (h : System Λ c K a b G P Q) (hl : Λ < 0) :
    0 < c := by
  let R := derivWithin Q I
  have cr : ContinuousOn R I :=
    (h.cq.derivWithin (uniqueDiffOn_Icc h.ordered) (m := ∞) (by simp)).continuousOn
  have dr (x : ℝ) (hx : x ∈ J) : HasDerivAt R (-2*c-6*Λ*G x) x := by
    apply (h.acc x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope R (fun t => -2*c-6*Λ*G t)
    h.ordered cr dr
  have he' := (eq_div_iff (sub_ne_zero.mpr h.ordered.ne')).mp he
  have sign : R b - R a < 0 := sub_neg.mpr (h.lb.trans h.la)
  have neg := neg_of_mul_neg_left (he' ▸ sign : (-2*c-6*Λ*G x)*(b-a) < 0) (sub_pos.mpr h.ordered).le
  linarith [mul_neg_of_neg_of_pos hl (h.pg x (Ioo_subset_Icc_self hx))]

private theorem first_flux (r : RegularSphericalData a b d) (hx : x ∈ J)
    (recP : d.g11 x = d.gamma x*(2*c+2*Λ*d.gamma x+
        deriv d.determinant x*deriv d.gamma x + d.determinant x*deriv (deriv d.gamma) x)) :
    HasDerivAt (fun y => Q d y * (deriv d.gamma y/d.gamma y))
      (d.g11 x/d.gamma x - 2*c - 2*Λ*d.gamma x) x := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have ht := (dif (smoothD r) hx).fun_mul (dif2 r.smooth_gamma hx)
  refine (ht.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [recP]; field_simp; ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have gt := (r.gamma_positive t (Ioo_subset_Icc_self ht)).ne'
    unfold Q
    field_simp

set_option maxHeartbeats 1200000 in
private theorem second_flux (r : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (hx : x ∈ J) (hk : twist d x = k) :
    HasDerivAt (fun y => Q d y * (deriv d.g11 y/d.g11 y))
      (k^2/(d.gamma x*d.g11 x^2) - d.g11 x/d.gamma x - 2*Λ*d.gamma x) x := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hp := (r.angular_positive x hx).1.ne'
  have hq := (dif r.smooth_gamma hx).fun_mul (dif (smoothD r) hx)
  refine (hq.fun_mul ((dif2 r.smooth_g11 hx).fun_div (dif r.smooth_g11 hx) hp)).congr_deriv ?_
  have hs := twist_sq r hx
  change twist d x ^ 2 = _ * (_ - d.g11 x^2 * E d x) at hs
  rw [hk, energy r v hx] at hs
  rw [hs,entryP r v x hx]
  field_simp
  ring

/-- Recover all three scalar equations, the signed base and the constant
twist from the unchanged hypotheses on an arbitrary volume interval. -/
theorem necessary (hl : Λ < 0) (r : RegularSphericalData a b d)
    (v : VacuumEquations Λ a b d) :
    ∃ c k : ℝ, 0 < c ∧ k ≠ 0 ∧ (∀ x ∈ J, twist d x = k) ∧
      System Λ c (k^2) a b d.gamma d.g11 (Q d) := by
  obtain ⟨c,acc,p⟩ := base r v
  obtain ⟨k,hk⟩ := twist_conserved r (entryP r v) (entryY r v)
  obtain ⟨hne,pp⟩ := NegativeTwist.nonzero hl r v hk
  have sl (x : ℝ) (hx : x ∈ I) (hz : d.determinant x = 0) :
      derivWithin (Q d) I x = d.gamma x * derivWithin d.determinant I x := by
    have hg := (r.smooth_gamma.differentiableOn (by simp) x hx).hasDerivWithinAt
    have hd := ((smoothD r).differentiableOn (by simp) x hx).hasDerivWithinAt
    unfold Q
    rw [(hg.fun_mul hd).derivWithin (uniqueDiffOn_Icc r.interval_nonempty x hx)]
    simp [hz]
  have ha := left_mem_Icc.mpr r.interval_nonempty.le
  have hb := right_mem_Icc.mpr r.interval_nonempty.le
  have h : System Λ c (k^2) a b d.gamma d.g11 (Q d) := by
    refine ⟨r.interval_nonempty,r.smooth_gamma,r.smooth_g11,r.smooth_gamma.mul (smoothD r),
      r.gamma_positive,pp,fun x hx => mul_pos (r.gamma_positive x (Ioo_subset_Icc_self hx))
      (r.angular_positive x hx).2, ?_, ?_, ?_, ?_, acc, fun x hx => first_flux r hx (p x hx),
      fun x hx => second_flux r v hx (hk x hx)⟩
    · simp [Q,r.determinant_zero.1]
    · simp [Q,r.determinant_zero.2]
    · rw [sl a ha r.determinant_zero.1]
      exact mul_pos (r.gamma_positive a ha) r.simple_zeros.1
    · rw [sl b hb r.determinant_zero.2]
      exact mul_neg_of_pos_of_neg (r.gamma_positive b hb) r.simple_zeros.2
  exact ⟨c,k,h.base_pos hl,hne,hk,h⟩

#print axioms System.base_pos
#print axioms necessary
end PC3461.Negative
end
