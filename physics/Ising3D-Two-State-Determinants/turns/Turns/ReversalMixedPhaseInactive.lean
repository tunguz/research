import Turns.ReversalProjectionJet
import Turns.ReversalMixedJetCalc

/-!
# One moving inactive phase of the saturated tensor

Keep the second or third phase equal to 1-w. The numerator of the
first logarithmic derivative in the active coordinate u and its
denominator are both exactly linear in w. We work with the signed
derivative selected by the active moment.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open Projection.Jet

variable {R : Type*} [CommRing R]

def c (B y : R) := y*((1-B^2)*y-1)
def a (B Q y : R) := y^2*((1-B)*y-(1+B*Q))
def form (B Q y w u : R) := 1-y + c B y*w + (2*y*(1-y)+a B Q y*w)*u

theorem jet_left (B Q y w u : R) :
    scaled 1 B 2 1 Q y 0 ![0,1-w,1] ![u,0,0] = form B Q y w u := by
  simp [scaled,form,c,a]
  ring

theorem jet_right (B Q y w u : R) :
    scaled 1 B 2 1 Q y 0 ![0,1,1-w] ![u,0,0] = form B Q y w u := by
  simp [scaled,form,c,a]
  ring

def f₁ (B Q y : R) := 2*y*c B y - a B Q y
def f₂ (B Q y : R) := -c B y * f₁ B Q y

theorem c_one (B : R) : c B 1 = -B^2 := by unfold c; ring
theorem a_one (B Q : R) : a B Q 1 = -B*(1+Q) := by unfold a; ring

theorem f₂_one (B Q : R) : f₂ B Q 1 = -B^3*(2*B-1-Q) := by
  rw [f₂,f₁,c_one,a_one]
  ring

theorem f₂_jet (B Q : R) : f₂ B Q 1 = (phaseJet B Q).coeff 2 := by
  rw [f₂_one,phase_coeff]

open PowerSeries

theorem quotient (B Q y : R) (L : PowerSeries R) (hy : IsUnit (1-y))
    (h : L * (C (1-y) + C (c B y)*X) = -(C (2*y*(1-y)) + C (a B Q y)*X)) :
    coeff 0 L = -2*y ∧ coeff 1 L*(1-y)=f₁ B Q y ∧ coeff 2 L*(1-y)^2=f₂ B Q y := by
  have h₀ : coeff 0 L = -2*y := by
    apply hy.mul_right_cancel
    rw [coeff_zero_eq_constantCoeff_apply, neg_mul]
    have h0 := congrArg constantCoeff h
    simpa only [map_mul,map_add,map_neg,constantCoeff_C,constantCoeff_X,mul_zero,add_zero,
      neg_mul] using h0
  rw [mul_add, ← mul_assoc L] at h
  have h₁ := congrArg (coeff 1) h
  have h₂ := congrArg (coeff 2) h
  rw [map_add,coeff_mul_C,coeff_succ_mul_X,coeff_mul_C,h₀,map_neg,map_add,
    coeff_C,coeff_succ_mul_X,coeff_C] at h₁
  rw [map_add,coeff_mul_C,coeff_succ_mul_X,coeff_mul_C,map_neg,map_add,
    coeff_C,coeff_succ_mul_X,coeff_C] at h₂
  norm_num at h₁ h₂
  refine ⟨h₀,?_,?_⟩
  · unfold f₁
    linear_combination h₁
  · unfold f₂ f₁
    linear_combination (1-y)*h₂ - c B y*h₁

end Turns.ReversalMixed.Phase
