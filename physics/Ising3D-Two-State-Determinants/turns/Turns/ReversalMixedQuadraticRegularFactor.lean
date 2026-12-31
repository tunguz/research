import Turns.ReversalMixedQuadraticRegularTensor
import Turns.ReversalMixedQuadraticFactor

/-! # The quadratic determinant term after multiplication by the moving factor -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree

theorem localized_of_square {R : Type*} [CommRing R] (M B ρ ℓ : R) {f : Double (A R)}
    (hf : ∀ n, Bound 2 (coeff n (transpose _ f)))
    (hp : Poly (f * graded (family M B ρ ℓ 0 0 0)^2)) (n r : ℕ) :
    Decay.Localized (Decay.PoleGroup.factor (C (M+B)))
      (output 2 r (coeff n (transpose _ (f * embed (front M B ρ ℓ)^2)))) := by
  obtain ⟨G,U,W,he,hg,hu,hw,hn⟩ := factor M B ρ ℓ
  exact localized_tensor hf hp he (front_adm _ _ _ _) hg hu hw hn n r

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
