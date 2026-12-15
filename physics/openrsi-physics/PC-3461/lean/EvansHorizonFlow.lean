import EvansHorizon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Uniform constant-coefficient propagation on the horizon side.
All norms here are in the unscaled product of sup norm spaces. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Horizon

def cl (f : Jet →ₗ[ℝ] Jet) : Jet →L[ℝ] Jet := LinearMap.toContinuousLinearMap f
def nil (j : ℕ) : Jet →L[ℝ] Jet := cl ((L^j) * (1-Z))

def envelope : ℝ :=
  ‖cl P‖ + ‖cl (Z-P)‖ + ‖nil 0‖ + ‖nil 1‖ + ‖nil 2‖ + ‖nil 3‖

/-- The two eigenspaces and the generalized zero eigenspace of L.
The last contributes the polynomial of degree three. -/
def flow (k t : ℝ) : Jet →L[ℝ] Jet :=
  cl P + Real.exp (-(2*k*t)) • cl (Z-P) +
  Real.exp (-(k*t)) • nil 0 +
  (Real.exp (-(k*t)) * (k*t)) • nil 1 +
  (Real.exp (-(k*t)) * ((k*t)^2 / 2)) • nil 2 +
  (Real.exp (-(k*t)) * ((k*t)^3 / 6)) • nil 3

theorem flow_start (k : ℝ) (z : Jet) : flow k 0 z = z := by
  norm_num [flow]
  change P z + (Z z - P z) + (z - Z z) = z
  module

theorem monomial {s : ℝ} (hs : 0 ≤ s) (j : ℕ) (D : Jet →L[ℝ] Jet) :
    ‖(Real.exp (-s) * (s^j / (j.factorial : ℝ))) • D‖ ≤ ‖D‖ := by
  have hm := Real.pow_div_factorial_le_exp s hs j
  have he : Real.exp (-s) * (s^j / (j.factorial : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos s), mul_one]
    exact hm
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) he

theorem flow_bound {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) : ‖flow k t‖ ≤ envelope := by
  have h₀ := monomial (mul_nonneg hk ht) 0 (nil 0)
  have h₁ := monomial (mul_nonneg hk ht) 1 (nil 1)
  have h₂ := monomial (mul_nonneg hk ht) 2 (nil 2)
  have h₃ := monomial (mul_nonneg hk ht) 3 (nil 3)
  norm_num [Nat.factorial] at h₀ h₁ h₂ h₃
  have he : ‖Real.exp (-(2*k*t)) • cl (Z-P)‖ ≤ ‖cl (Z-P)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le le_rfl he) h₀) h₁) h₂) h₃

theorem flow_cont (k : ℝ) : Continuous (flow k) := by
  unfold flow
  fun_prop

private theorem nil_last (z : Jet) : L (nil 3 z) = 0 := by
  change L (L (L (L (z - L (L (L (L z))))))) = 0
  simp only [map_sub, L_six, sub_self]

private theorem neg_part (z : Jet) : L (cl (Z-P) z) = -(cl (Z-P) z) := by
  change L (Z z - P z) = -(Z z - P z)
  rw [map_sub, L_P]
  change L (Z z) - (1 / 2 : ℝ) • (Z z + L (Z z)) =
    -(Z z - (1 / 2 : ℝ) • (Z z + L (Z z)))
  module

/-- The kernel is a propagator for -K, verified by differentiation. -/
theorem flow_deriv (k t : ℝ) (z : Jet) :
    HasDerivAt (fun u => flow k u z) (-K k (flow k t z)) t := by
  have h := (hasDerivAt_id' t).const_mul k
  have he := h.neg.exp
  have h2 := ((hasDerivAt_id' t).const_mul (2*k)).neg.exp
  have hn₀ : L (nil 0 z) = nil 1 z := rfl
  have hn₁ : L (nil 1 z) = nil 2 z := rfl
  have hn₂ : L (nil 2 z) = nil 3 z := rfl
  have hp : L (cl P z) = cl P z := L_P z
  have e := (((((hasDerivAt_const t (cl P z)).add (h2.smul_const (cl (Z-P) z))).add
    (he.smul_const (nil 0 z))).add
    ((he.mul h).smul_const (nil 1 z))).add
    ((he.mul ((h.pow 2).div_const 2)).smul_const (nil 2 z))).add
    ((he.mul ((h.pow 3).div_const 6)).smul_const (nil 3 z))
  simp only [flow, add_apply, smul_apply]
  convert e using 1
  simp only [K, LinearMap.smul_apply, LinearMap.sub_apply,
    map_add, map_smul, hn₀, hn₁, hn₂, nil_last, hp, neg_part]
  norm_num
  module

#print axioms flow_start
#print axioms flow_deriv
#print axioms flow_cont
#print axioms flow_bound

end PC3461.Evans.Horizon
