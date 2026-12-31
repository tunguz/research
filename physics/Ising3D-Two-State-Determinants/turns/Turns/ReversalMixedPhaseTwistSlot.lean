import Turns.ReversalMixedPhaseInactive

/-!
# The two inactive moments of one moving slot

Clear the cube of the thermal denominator before extracting the
coefficient linear in the small parameters. The identities hold in
arbitrary commutative rings, even with zero divisors.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries
variable {R : Type*} [CommRing R]

def slot (B P E Q y : R) :=
  (P*y-2*E*y^2)*(2*(c B y)^2+(1-y)*c B y) -
    (y^2*(E-P-B*Q+E*(1-B)*y))*(2*c B y*(1-y)+(1-y)^2)

theorem weightNumerator (B P E Q y : R) (L : R⟦X⟧)
    (h : L * (C (1-y) + C (c B y)*X) =
      C (P*y-2*E*y^2) + C (y^2*(E-P-B*Q+E*(1-B)*y))*X) :
    (2*coeff 2 L - coeff 1 L)*(1-y)^3 = slot B P E Q y := by
  rw [mul_add, ← mul_assoc L] at h
  have h₀ := congrArg (coeff 0) h
  have h₁ := congrArg (coeff 1) h
  have h₂ := congrArg (coeff 2) h
  rw [map_add,coeff_mul_C,map_add,coeff_C] at h₀
  rw [map_add,coeff_mul_C,coeff_succ_mul_X,coeff_mul_C,map_add,
    coeff_C,coeff_succ_mul_X,coeff_C] at h₁ h₂
  norm_num at h₀ h₁ h₂
  unfold slot
  linear_combination 2*(1-y)^2*h₂ - (1-y)*(2*c B y+(1-y))*h₁ + c B y*(2*c B y+(1-y))*h₀

theorem linearSlot (B P Q E y a : R) :
    slot B (a*P) (a*E) (a*Q) y = a * slot B P E Q y := by
  unfold slot
  ring

end Turns.ReversalMixed.Phase
