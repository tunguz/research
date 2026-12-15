import EvansScale
import EvansSemigroup

/- The degree-130 test uses the conjugated kernel, including its operator
norm. A bound using the unscaled generator loses too much here. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Horizon

def scaledFlow (k t : ℝ) := conj (flow k t)
def scaledK (k : ℝ) := (conj (cl (K k))).toLinearMap

theorem scaled_start (k : ℝ) (z : Jet) : scaledFlow k 0 z = z := by
  simp only [scaledFlow, conj, ContinuousLinearMap.comp_apply, flow_start, inv_scale]

theorem scaled_add (k s t : ℝ) (z : Jet) :
    scaledFlow k s (scaledFlow k t z) = scaledFlow k (s+t) z := by
  simp only [scaledFlow, conj, ContinuousLinearMap.comp_apply, scale_inv, flow_add]

theorem scaled_deriv (k t : ℝ) (z : Jet) :
    HasDerivAt (fun u => scaledFlow k u z) (-scaledK k (scaledFlow k t z)) t := by
  have h := (scale (fun i => (weights i)⁻¹)).hasFDerivAt.comp_hasDerivAt t
    (flow_deriv k t (scale weights z))
  simp only [scaledK, scaledFlow, conj, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, scale_inv]
  rw [map_neg] at h
  exact h

theorem scaled_cont (k : ℝ) : Continuous (scaledFlow k) :=
  continuous_const.clm_comp ((flow_cont k).clm_comp continuous_const)

theorem scaled_bound {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    ‖scaledFlow k t‖ ≤ scaledEnvelope := by
  have h : scaledFlow k t =
      conj (cl P) + Real.exp (-(2*k*t)) • conj (cl (Z-P)) +
      Real.exp (-(k*t)) • conj (nil 0) +
      (Real.exp (-(k*t)) * (k*t)) • conj (nil 1) +
      (Real.exp (-(k*t)) * ((k*t)^2 / 2)) • conj (nil 2) +
      (Real.exp (-(k*t)) * ((k*t)^3 / 6)) • conj (nil 3) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [scaledFlow, conj, flow, ContinuousLinearMap.comp_apply,
      add_apply, smul_apply, map_add, map_smul]
  rw [h]
  have h₀ := monomial (mul_nonneg hk ht) 0 (conj (nil 0))
  have h₁ := monomial (mul_nonneg hk ht) 1 (conj (nil 1))
  have h₂ := monomial (mul_nonneg hk ht) 2 (conj (nil 2))
  have h₃ := monomial (mul_nonneg hk ht) 3 (conj (nil 3))
  norm_num [Nat.factorial] at h₀ h₁ h₂ h₃
  have he : ‖Real.exp (-(2*k*t)) • conj (cl (Z-P))‖ ≤ ‖conj (cl (Z-P))‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le le_rfl he) h₀) h₁) h₂) h₃

theorem scaledEnvelope_pos : 0 < scaledEnvelope := by
  have h : scaledFlow 0 0 ≠ 0 := by
    intro e
    have h0 := scaled_start 0 ((fun _ => 1), (fun _ => 0))
    rw [e] at h0
    exact zero_ne_one (congrArg (fun q : Jet => q.1 0) h0)
  exact (norm_pos_iff.mpr h).trans_le (scaled_bound le_rfl le_rfl)

#print axioms scaled_start
#print axioms scaled_add
#print axioms scaled_deriv
#print axioms scaled_cont
#print axioms scaled_bound
#print axioms scaledEnvelope_pos
end PC3461.Evans.Horizon
