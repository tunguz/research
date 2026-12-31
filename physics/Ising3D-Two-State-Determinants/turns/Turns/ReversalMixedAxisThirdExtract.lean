import Turns.ReversalMixedAxisThird
import Turns.AxisLog
import Turns.ReversalProjectionMomentsTensor

/-!
# The fully negative coefficient in the cubic logarithm

In the component where each negative phase exponent costs exactly one
perturbation degree, the active variables are the three inverse phases.
The constant denominator is r. We normalize the other three coefficients
by its inverse and compute the logarithm in characteristic zero before
using the integral formula for descent.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries
open Reversal.ProjectionMoments (Phases Exponents)
open AddMonoidAlgebra (single)

variable {R : Type*} [CommRing R]

theorem coeff_log_three [Algebra ℚ R] (p : R⟦X⟧) (hp : constantCoeff p = 1) :
    3 * coeff 3 (logOf p) =
      3 * coeff 3 p - 3 * (coeff 1 p * coeff 2 p) + coeff 1 p^3 := by
  have h := Turns.Axis.derivative_logOf_mul_self p hp
  have h₁ := congrArg (coeff 0) h
  have h₂ := congrArg (coeff 1) h
  have h₃ := congrArg (coeff 2) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h₁ h₂ h₃
  norm_num [Finset.sum_range_succ, coeff_derivative,coeff_zero_eq_constantCoeff_apply,hp] at h₁ h₂ h₃
  linear_combination h₃ - coeff 1 p*h₂ - (coeff 2 p-(coeff 1 p)^2)*h₁

def e₁ (a : R) : Phases R :=
  single (-1,0,0) a + single (0,-1,0) a + single (0,0,-1) a

def e₂ (a : R) : Phases R :=
  single (-1,-1,0) a + single (-1,0,-1) a + single (0,-1,-1) a

def e₃ (a : R) : Phases R := single (-1,-1,-1) a

def target : Exponents := (-1,-1,-1)

theorem mixed (a b : R) : (e₁ a * e₂ b).coeff target = 3 * (a*b) := by
  simp only [e₁,e₂,target,mul_add,add_mul,AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  norm_num
  ring

set_option maxHeartbeats 1000000 in
theorem cube (a : R) : (e₁ a ^ 3).coeff target = 6 * a^3 := by
  rw [pow_succ, pow_two]
  simp only [e₁,target,mul_add,add_mul,AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  norm_num
  ring

theorem triple [Algebra ℚ R] {p : (Phases R)⟦X⟧} (hp : constantCoeff p = 1)
    {a b c : R} (h₁ : coeff 1 p = e₁ a) (h₂ : coeff 2 p = e₂ b)
    (h₃ : coeff 3 p = e₃ c) :
    (coeff 3 (logOf p)).coeff target = c - 3*a*b + 2*a^3 := by
  have h := congrArg (fun z : Phases R => z.coeff target) (coeff_log_three p hp)
  simp only [h₁,h₂,h₃,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,AddMonoidAlgebra.coeff_ofNat_mul,mixed,cube] at h
  rw [show (e₃ c).coeff target = c by simp [e₃,target,AddMonoidAlgebra.coeff_single]] at h
  have hu : IsUnit (3:R) := by
    simpa only [map_ofNat] using (algebraMap ℚ R).isUnit_map
      (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℚ) ≠ 0))
  apply hu.mul_left_cancel
  linear_combination h

/-- The three active projections each contribute a minus sign. -/
theorem from_log [Algebra ℚ R] (M B t : R) {v : R⟦X⟧} (hv : v*r M B = 1)
    {p : (Phases R⟦X⟧)⟦X⟧} (hp : constantCoeff p = 1)
    (h₁ : coeff 1 p = e₁ (v*A M B t)) (h₂ : coeff 2 p = e₂ (v*D M B t))
    (h₃ : coeff 3 p = e₃ (v*N t)) :
    Formula M B t (-(coeff 3 (logOf p)).coeff target) := by
  rw [Formula,triple hp h₁ h₂ h₃]
  generalize r M B = z at *
  generalize A M B t = a
  generalize D M B t = b
  generalize N t = c
  linear_combination (-c*z^2 + 3*a*b*z*(v*z+1) - 2*a^3*((v*z)^2+v*z+1))*hv

end Turns.ReversalMixed.Third
