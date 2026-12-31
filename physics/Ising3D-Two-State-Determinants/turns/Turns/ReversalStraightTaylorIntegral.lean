import Turns.ReversalPolesScalar
import Turns.ReversalStraightTaylorConv
import Turns.ReversalStraightTaylorNorm
import Turns.ReversalProjectionFormalNorm
import Turns.ReversalStraightNormRows

/-!
# Integral Laurent coefficients of the six-variable norm

The existence argument produces Laurent polynomials independently at
each parameter monomial. The Euler identity then forces their Taylor
coefficients to equal the integral norm coefficients of the unscaled
walk divided by the correct radial powers.
-/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open PowerSeries Infinity ReversalMixed Poles
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]
    {Z : Exp → K[T;T⁻¹]}

theorem norm_coeff (h₀ : Z 0 = 1)
    (h₁ : ∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0)
    (he : Conv 1 Z (F K)) (law : Raw.ScalarOver (Vars K))
    (n : ℕ) (d : Exp) :
    coeff n (Decay.expand (Z d)) = (normPoly (2:K)⁻¹ n).coeff (idx d) :=
  norm_eq h₀ h₁ he law (normPoly_zero _) normPoly_derivative n d

variable [IsUltrametricDist K]

theorem integral_norm (h₀ : Z 0 = 1)
    (h₁ : ∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0)
    (he : Conv 1 Z (F K)) (law : Raw.ScalarOver (Vars K)) (h₃ : ‖(3:K)‖ < 1) :
    Integral Z := by
  intro d n
  rw [norm_coeff h₀ h₁ he law]
  exact normPoly_integral (half h₃) (half_eq h₃) n d

theorem exists_integral_norm (law : Raw.ScalarOver (Vars K)) (h₃ : ‖(3:K)‖ < 1) :
    ∃ Z : Exp → K[T;T⁻¹], Z 0 = 1 ∧
      (∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0) ∧ Conv 1 Z (F K) ∧
      Integral Z := by
  obtain ⟨Z,h₀,h₁,he⟩ := exists_formal_norm (F_zero K) (log_exists_zero K)
  exact ⟨Z,h₀,h₁,he,integral_norm h₀ h₁ he law h₃⟩

def actualFirst {Q : ℚ} (h₃ : ‖(3:K)‖ < 1)
    (x : Poles.RepeatScaled Q K) (μ : integers K) (hm : μ*x.M = 1) :
    Expansion (chart x μ) (principal K box) (((Q:K)/2)/2) ((μ:K)*x.y) :=
  first (Raw.scalarOver _) h₃ x μ hm

theorem actual_norm (h₃ : ‖(3:K)‖ < 1) :
    ∃ Z : Exp → K[T;T⁻¹], Z 0 = 1 ∧
      (∀ d, d ≠ 0 → constantCoeff (Decay.expand (Z d)) = 0) ∧ Conv 1 Z (F K) ∧
      Integral Z :=
  exists_integral_norm (Raw.scalarOver _) h₃

end Turns.Reversal.Straight.Taylor
