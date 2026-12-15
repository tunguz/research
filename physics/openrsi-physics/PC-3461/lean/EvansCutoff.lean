import EvansCutoffSmooth
import EvansEinsteinVerified

/-! A single field on the exterior with the ingoing representative near
the horizon and the normalizable representative near infinity. The two
collar identities include the endpoints of the transition. -/
open Set Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans.Symbol

theorem cutoff_inner (s : Rate) (a b g : Amplitude) (τ : ℝ) (p : Domain)
    (hw : p.w = w s) (hy : p.r ≤ 1) :
    cutoffField s a b g τ p = joinedField s a b g τ p := by
  ext i j
  simp only [cutoffField,of_apply,cutoff_lie s g τ p hw,cutoff_left hy,
    cutoff_left_deriv hy,zero_mul,add_zero]

theorem cutoff_outer {s : Rate} {a b g : Amplitude}
    (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
    (τ : ℝ) (p : Domain) (hw : p.w = w s) (hy : 2 ≤ p.r) :
    cutoffField s a b g τ p = outerMode s b τ p := by
  ext i j
  have h : 1 ≤ p.r := le_trans (by norm_num) hy
  simp only [cutoffField,of_apply,cutoff_lie s g τ p hw,cutoff_right hy,
    cutoff_right_deriv hy,zero_mul,one_mul,add_zero,joined_outer hmatch τ p hw h,
    sub_add_cancel,outerMode,Matrix.neg_apply]

theorem cutoff_time (s : Rate) (a b g : Amplitude) (T : ℝ) (p : Domain)
    (hw : p.w = w s) :
    cutoffField s a b g (Kerr.ω*T) p = Real.exp (s.val*T) • cutoffField s a b g 0 p := by
  have he : w s * (Kerr.ω * T) = s.val * T := by
    rw [← mul_assoc,w,Kerr.ω,div_mul_cancel₀ _ (by positivity)]
  ext i j
  rw [Matrix.smul_apply,cutoff_expansion _ _ _ _ _ _ hw,cutoff_expansion _ _ _ _ _ _ hw,
    he,Kerr.ω,field_time]
  simp only [Matrix.smul_apply,smul_eq_mul,mul_zero,Real.exp_zero,one_mul]
  ring

theorem cutoff_limit {α : Type*} {F : Filter α} {p : α → Domain} {μ : ℝ}
    (hr : Tendsto (fun x => (p x).r) F atTop) (hm : ∀ x, (p x).m = μ)
    {s : Rate} {a b g : Amplitude}
    (hmatch : innerPlane s *ᵥ a + outerPlane s *ᵥ b + Junction.gauge (w s) *ᵥ g = 0)
    (hw : ∀ x, (p x).w = w s) (τ : ℝ) (i j : Idx) :
    Tendsto (fun x => cutoffField s a b g τ (p x) i j / ((p x).r+7/5)) F (𝓝 0) := by
  refine (outer_limit hr hm s b τ i j).congr' ?_
  filter_upwards [hr.eventually (eventually_ge_atTop 2)] with x hx
  rw [cutoff_outer hmatch τ (p x) (hw x) hx]

#print axioms cutoff_inner
#print axioms cutoff_outer
#print axioms cutoff_time
#print axioms cutoff_limit
end PC3461.Evans.Symbol
