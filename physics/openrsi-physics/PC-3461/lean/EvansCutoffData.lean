import EvansJoinedEquation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Cut off the residual displacement, retaining its full Lie derivative.
The additional radial entries are the product rule terms from differentiating
the cutoff factor. They vanish off the transition interval. -/
open Set Matrix
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Symbol

def extraCoef (i j l : Idx) : Function2 :=
  (if i = 4 then add5 (fun k => met k j * xiBasis k l) else 0) +
  (if j = 4 then add5 (fun k => met i k * xiBasis k l) else 0)

def cutoff (y : ℝ) := Real.smoothTransition (y-1)

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem cutoff_hasDeriv (y : ℝ) : HasDerivAt cutoff (deriv cutoff y) y :=
  (cutoff_smooth.differentiable (by simp) y).hasDerivAt

theorem cutoff_left {y : ℝ} (hy : y ≤ 1) : cutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy)

theorem cutoff_right {y : ℝ} (hy : 2 ≤ y) : cutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_left_deriv {y : ℝ} (hy : y ≤ 1) : deriv cutoff y = 0 := by
  have hd : HasDerivWithinAt cutoff 0 (Iic y) y :=
    (hasDerivAt_const y (0:ℝ)).hasDerivWithinAt.congr
      (fun t ht => cutoff_left (le_trans ht hy)) (cutoff_left hy)
  rw [← (cutoff_hasDeriv y).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic y),
    hd.derivWithin (uniqueDiffWithinAt_Iic y)]

theorem cutoff_right_deriv {y : ℝ} (hy : 2 ≤ y) : deriv cutoff y = 0 := by
  have hd : HasDerivWithinAt cutoff 0 (Ici y) y :=
    (hasDerivAt_const y (1:ℝ)).hasDerivWithinAt.congr
      (fun t ht => cutoff_right (le_trans hy ht)) (cutoff_right hy)
  rw [← (cutoff_hasDeriv y).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici y),
    hd.derivWithin (uniqueDiffWithinAt_Ici y)]

theorem cutoff_deriv_support : Function.support (deriv cutoff) ⊆ Ioo (1:ℝ) 2 := by
  intro y hy
  exact ⟨lt_of_not_ge (fun h => hy (cutoff_left_deriv h)),
    lt_of_not_ge (fun h => hy (cutoff_right_deriv h))⟩

def cutDisplacement (V : ℝ → Amplitude) (y : ℝ) : Amplitude := cutoff y • V y

def cutoffField (s : Rate) (a b g : Amplitude) : MetricField :=
  fun τ p => Matrix.of fun i j => joinedField s a b g τ p i j +
    lie (cutDisplacement (displacement (w s) g)) τ p i j

#print axioms cutoff_smooth
#print axioms cutoff_deriv_support
end PC3461.Evans.Symbol
