import EvansCoordinate
import EvansCodazziExact
import EvansContractionBase
import EvansContraction0
import EvansContraction1
import EvansContraction2
import EvansContraction3
import EvansContraction4
import EvansContraction5
import EvansContraction6
import EvansContraction7
import EvansContraction8
import EvansContraction9
import EvansContraction10
import EvansContraction11
import EvansContraction12
import EvansContraction13
import EvansContraction14
import EvansContraction15
import EvansContraction16
import EvansContraction17
import EvansContraction18
import EvansContraction19

/-! The full five-dimensional linearized Einstein equation on each radial
piece. Every one of the 25 components is checked for every latitude, time,
positive radius in the respective open interval, and admissible frequency.
There is no projection at a sample latitude in the curvature check. -/
open Matrix Finset Set
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

theorem contractions (t : Dir) (i j : Idx) : correct t i j = true := by
  fin_cases t
  · exact contraction0 i j
  · exact contraction1 i j
  · exact contraction2 i j
  · exact contraction3 i j
  · exact contraction4 i j
  · exact contraction5 i j
  · exact contraction6 i j
  · exact contraction7 i j
  · exact contraction8 i j
  · exact contraction9 i j
  · exact contraction10 i j
  · exact contraction11 i j
  · exact contraction12 i j
  · exact contraction13 i j
  · exact contraction14 i j
  · exact contraction15 i j
  · exact contraction16 i j
  · exact contraction17 i j
  · exact contraction18 i j
  · exact contraction19 i j

theorem curvature_identity (p : Domain) (t : Dir) (i j : Idx) :
    (contracted t i j).change.val p = ∑ k, (constraintForm i j k).val p *
      constraintMatrix p.r p.w k t := by
  have h := Scalar.sound_eq (contractions t i j) p
  rw [h,predicted]
  have he (f : Idx → Scalar) : (add5 f).val p = ∑ k, (f k).val p := by
    rw [← add5_real]
    simp [add5]
  rw [he]
  simp only [Scalar.val_mul,Fraction.expr_eq _ (codazzi_radial _ _),constraintMatrix,of_apply]

theorem background_vacuum (R : Response) (i j : Idx) :
    R.equation i j 0 = 0 := by
  have h : (contracted 0 i j).base.val R.p = R.equation i j 0 :=
    (R.along.vacuum i j).1 0
  exact h.symm.trans (Scalar.sound (contractionBase i j) R.p)

theorem full_residual (R : Response) (i j : Idx) :
    HasDerivAt (R.equation i j)
      (R.e * ∑ k, (constraintForm i j k).val R.p *
        ((constraintMatrix R.p.r R.p.w) *ᵥ R.J) k) 0 := by
  apply (R.equation_deriv i j).congr_deriv
  simp only [Response.weigh,curvature_identity,mulVec,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem full_vacuum (R : Response)
    (hc : constraintMatrix R.p.r R.p.w *ᵥ R.J = 0) (i j : Idx) :
    HasDerivAt (R.equation i j) 0 0 := by
  simpa only [hc,Pi.zero_apply,mul_zero,sum_const_zero] using full_residual R i j

theorem field_equation (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain)
    (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (i j : Idx) :
    let F := fun ε => Einstein (metricLine b s a ε) i j τ p
    F 0 = 0 ∧ HasDerivAt F 0 0 := by
  have h := equation_near b s a τ p hp hw i j
  have hc := physicalSum_annihilates b s a (radial_mem hp).1
  rw [← hw] at hc
  exact ⟨h.eq_of_nhds.trans (background_vacuum _ i j),
    (full_vacuum (response b s a τ p) hc i j).congr_of_eventuallyEq h⟩

#print axioms curvature_identity
#print axioms full_residual
#print axioms field_equation
end PC3461.Evans.Symbol
