import EvansJunctionInfinity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Constant propagation at conformal infinity. M₀² = -2 M₀ gives
the exponential as a linear polynomial in M₀. The operator norm uses
the product of the maximum norms on the two ten-component blocks. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Infinity

def flow (t : ℝ) : Jet →L[ℝ] Jet :=
  ContinuousLinearMap.id ℝ Jet +
    ((1 - Real.exp (-2 * t)) / 2) • LinearMap.toContinuousLinearMap M₀

theorem flow_apply (t : ℝ) (z : Jet) :
    flow t z = z + ((1 - Real.exp (-2 * t)) / 2) • M₀ z := rfl

theorem flow_start (z : Jet) : flow 0 z = z := by
  simp [flow_apply]

theorem flow_add (s t : ℝ) (z : Jet) :
    flow s (flow t z) = flow (s+t) z := by
  simp only [flow_apply, map_add, map_smul, indicial, mul_add, Real.exp_add]
  module

theorem flow_deriv (t : ℝ) (z : Jet) :
    HasDerivAt (fun u => flow u z) (M₀ (flow t z)) t := by
  have h := (((hasDerivAt_const t (1:ℝ)).sub
    (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp)).div_const 2).smul_const (M₀ z)
  simp only [flow_apply, map_add, map_smul, indicial]
  convert (hasDerivAt_const t z).add h using 1
  module

theorem flow_cont : Continuous flow := by
  unfold flow
  fun_prop

/-- The upper block is a convex combination of q and -p/2.
The lower block stays fixed. -/
theorem flow_components (t : ℝ) (z : Jet) :
    flow t z = (Real.exp (-2*t) • z.1 - ((1 - Real.exp (-2*t))/2) • z.2, z.2) := by
  rw [flow_apply]
  refine Prod.ext ?_ ?_
  · change z.1 + ((1-Real.exp (-2*t))/2) • ((-2:ℝ) • z.1 - z.2) = _
    module
  · change z.2 + ((1-Real.exp (-2*t))/2) • (0 : Amplitude) = _
    rw [smul_zero, add_zero]

theorem flow_nonexpansive {t : ℝ} (ht : 0 ≤ t) : ‖flow t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul, flow_components, Prod.norm_def, Prod.norm_def]
  have h := Real.exp_le_one_iff.mpr (show -2 * t ≤ 0 by linarith)
  have h₁ := (Real.exp_pos (-2*t)).le
  have h₂ : 0 ≤ (1-Real.exp (-2*t))/2 := by linarith
  refine max_le ?_ (le_max_right _ _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖z.1‖ ‖z.2‖) h₁)
    (mul_le_mul_of_nonneg_left (le_max_right ‖z.1‖ ‖z.2‖) h₂)).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem flow_bound {t : ℝ} (ht : 0 ≤ t) : ‖flow t‖ ≤ 5/2 :=
  (flow_nonexpansive ht).trans (by norm_num)

/-- An arbitrary common diagonal scaling of both blocks. -/
def scale (d : Amplitude) : Jet →L[ℝ] Jet :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ((fun i => d i * z.1 i), (fun i => d i * z.2 i))
    map_add' := by intros; ext <;> simp [mul_add]
    map_smul' := by intros; ext <;> simp [mul_left_comm]
  }

theorem scale_apply (d : Amplitude) (z : Jet) :
    scale d z = ((fun i => d i * z.1 i), (fun i => d i * z.2 i)) := rfl

theorem scale_commute (d : Amplitude) (z : Jet) : M₀ (scale d z) = scale d (M₀ z) := by
  change ((-2:ℝ) • (scale d z).1 - (scale d z).2, (0 : Amplitude)) =
    scale d ((-2:ℝ) • z.1 - z.2, 0)
  ext i <;> simp [scale_apply]
  ring

theorem flow_scale (t : ℝ) (d : Amplitude) (z : Jet) :
    flow t (scale d z) = scale d (flow t z) := by
  rw [flow_apply, flow_apply, scale_commute, map_add, map_smul]

#print axioms flow_start
#print axioms flow_add
#print axioms flow_deriv
#print axioms flow_cont
#print axioms flow_nonexpansive
#print axioms flow_bound
#print axioms scale_commute
#print axioms flow_scale

end PC3461.Evans.Infinity
end
