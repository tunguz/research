import Turns.ReversalMixedAxisThirdActive

/-!
# A denominator-cleared cubic logarithmic derivative

First prove the identity without any division. The masks evaluate the
cubic functional by inclusion-exclusion. The integer three is cancelled
only in the characteristic-zero coefficient ring.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries
variable {R : Type*} [CommRing R]

theorem residual {F G : R⟦X⟧} (h : d⁄dX G * F = d⁄dX F) :
    3 * coeff 3 G * (constantCoeff F)^3 =
      3 * coeff 3 F * (constantCoeff F)^2 -
      3 * coeff 1 F * coeff 2 F * (constantCoeff F) + (coeff 1 F)^3 := by
  have h₁ := congrArg (coeff 0) h
  have h₂ := congrArg (coeff 1) h
  have h₃ := congrArg (coeff 2) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h₁ h₂ h₃
  norm_num [Finset.sum_range_succ, coeff_derivative,coeff_zero_eq_constantCoeff_apply] at h₁ h₂ h₃
  linear_combination (constantCoeff F)^2*h₃ - coeff 1 F*(constantCoeff F)*h₂ +
    ((coeff 1 F)^2-coeff 2 F*(constantCoeff F))*h₁

theorem alternate_three {z w : Mask → R} {d : R}
    (h : ∀ m, 3*z m*d^3 = w m) : 3*(alternating z)*d^3 = alternating w := by
  unfold alternating
  linear_combination -h ⟨true,true,true⟩ + h ⟨false,true,true⟩ + h ⟨true,false,true⟩ +
    h ⟨true,true,false⟩ - h ⟨true,false,false⟩ - h ⟨false,true,false⟩ -
    h ⟨false,false,true⟩ + h ⟨false,false,false⟩

end Turns.ReversalMixed.Third
