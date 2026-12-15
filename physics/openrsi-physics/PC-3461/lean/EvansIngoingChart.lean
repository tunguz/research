import EvansIngoingTime
import EvansEinsteinVerified

/-! The ingoing coordinates are v, Ψ, μ, φ, y. On the overlap
the first two stationary coordinates are τ = v − time y and
ψ = Ψ + angle y. We compute the Jacobian by differentiation. -/
open Set Matrix
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace PC3461.Evans.Future
open Symbol

abbrev Coord := Idx → ℝ

def stationary (x : Coord) : Coord :=
  ![x 0 - time (x 4),x 1 + angle (x 4),x 2,x 3,x 4]

def advanced (x : Coord) : Coord :=
  ![x 0 + time (x 4),x 1 - angle (x 4),x 2,x 3,x 4]

theorem left_inverse : Function.LeftInverse advanced stationary := by
  intro x
  funext i
  fin_cases i <;> simp [advanced,stationary]

theorem right_inverse : Function.RightInverse advanced stationary := by
  intro x
  funext i
  fin_cases i <;> simp [advanced,stationary]

theorem stationary_mem {x : Coord} (hx : x ∈ chartInterior) :
    stationary x ∈ chartInterior := hx

theorem advanced_mem {x : Coord} (hx : x ∈ chartInterior) :
    advanced x ∈ chartInterior := hx

theorem stationary_smooth : ContDiffOn ℝ ∞ stationary chartInterior := by
  have he (i : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) i chartInterior
  have ht := time_smooth.comp (he 4) (fun _ hx => hx.1)
  have ha := angle_smooth.comp (he 4) (fun _ hx => hx.1)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (he 0).sub ht
  · exact (he 1).add ha
  · exact he 2
  · exact he 3
  · exact he 4

theorem advanced_smooth : ContDiffOn ℝ ∞ advanced chartInterior := by
  have he (i : Idx) := contDiffOn_apply ℝ (fun _ => ℝ) (n := ∞) i chartInterior
  have ht := time_smooth.comp (he 4) (fun _ hx => hx.1)
  have ha := angle_smooth.comp (he 4) (fun _ hx => hx.1)
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (he 0).add ht
  · exact (he 1).sub ha
  · exact he 2
  · exact he 3
  · exact he 4

def jac (y : ℝ) : Square :=
  !![1,0,0,0,-pole y;
     0,1,0,0,twist y * pole y;
     0,0,1,0,0;
     0,0,0,1,0;
     0,0,0,0,1]

theorem jac_deriv {x : Coord} (hx : x ∈ chartInterior) (i j : Idx) :
    HasDerivAt (fun z => stationary (chartLine x j z) i) (jac (x 4) i j) 0 := by
  have h (u : Idx) : HasDerivAt (fun z => chartLine x j z u) (axis u j) 0 := by
    simp only [chartLine_apply]
    simpa only [mul_one] using! (((hasDerivAt_id' (0:ℝ)).const_mul (axis u j)).const_add (x u))
  have ht : HasDerivAt time (pole (x 4)) (chartLine x j 0 4) := by
    simpa [chartLine] using time_deriv hx.1
  have ha : HasDerivAt angle (twist (x 4) * pole (x 4)) (chartLine x j 0 4) := by
    simpa [chartLine] using angle_deriv hx.1
  fin_cases i
  · apply ((h 0).sub (ht.scomp 0 (h 4))).congr_deriv
    fin_cases j <;> norm_num [axis,jac]
  · apply ((h 1).add (ha.scomp 0 (h 4))).congr_deriv
    fin_cases j <;> norm_num [axis,jac]
  · apply (h 2).congr_deriv
    fin_cases j <;> norm_num [axis,jac]
  · apply (h 3).congr_deriv
    fin_cases j <;> norm_num [axis,jac]
  · apply (h 4).congr_deriv
    fin_cases j <;> norm_num [axis,jac]

def pullback (g : Coord → Square) (x : Coord) :=
  (jac (x 4))ᵀ * g (stationary x) * jac (x 4)

#print axioms left_inverse
#print axioms right_inverse
#print axioms stationary_smooth
#print axioms advanced_smooth
#print axioms jac_deriv
end PC3461.Evans.Future
