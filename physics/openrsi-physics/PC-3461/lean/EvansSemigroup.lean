import EvansHorizonFlow
import Mathlib.Analysis.ODE.Gronwall

/-! Composition of the explicit horizon flow. Running both solutions
along u ↦ s*u for 0 ≤ u ≤ 1 treats every real propagation time s. -/
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PC3461.Evans.Horizon

theorem flow_add (k s t : ℝ) (x : Jet) :
    flow k (s+t) x = flow k s (flow k t x) := by
  let f (u : ℝ) := flow k (s*u+t) x - flow k (s*u) (flow k t x)
  let f' (u : ℝ) := s • (-K k (f u))
  have hd (u : ℝ) : HasDerivAt f (f' u) u := by
    have h : HasDerivAt (fun v : ℝ => s*v) s u := by
      simpa using (hasDerivAt_id' u).const_mul s
    have h₁ := (flow_deriv k (s*u+t) x).scomp u (h.add_const t)
    have h₂ := (flow_deriv k (s*u) (flow k t x)).scomp u h
    refine (h₁.sub h₂).congr_deriv ?_
    dsimp only [f', f]
    rw [map_sub, neg_sub, ← smul_sub, neg_sub_neg]
  have hc : ContinuousOn f (Icc 0 1) :=
    fun u _ => (hd u).continuousAt.continuousWithinAt
  have h0 : f 0 = 0 := by simp [f, flow_start]
  have hb (u : ℝ) (_ : u ∈ Ico (0 : ℝ) 1) :
      ‖f' u‖ ≤ (‖s‖ * ‖cl (K k)‖) * ‖f u‖ := by
    rw [show f' u = s • (-cl (K k) (f u)) from rfl, norm_smul,
      norm_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((cl (K k)).le_opNorm (f u)) (norm_nonneg _)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc
    (fun u _ => (hd u).hasDerivWithinAt) h0 hb 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [f, mul_one, sub_eq_zero] using hz

#print axioms flow_add
end PC3461.Evans.Horizon
