import Turns.ReversalMixedQuadraticBridgeRows
import Turns.ReversalMixedQuadraticClear
import Turns.ReversalMixedQuadraticRegularFactor

/-!
# From the two active phases to the shifted quadratic rows

Multiplication by the scalar linear factor commutes with both phase
operations. The total-degree convolution is performed before truncating
the explicit powers of a₀ and shifting the Y index.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic
open PowerSeries RepeatDegree
variable {R : Type*} [CommRing R]

private def pairMap (f : Double (A R)) (n r : ℕ) : R⟦X⟧⟦X⟧ :=
  output 2 r (coeff n (transpose _ f))

private lemma output_sum {ι : Type*} (r : ℕ) (s : Finset ι) (u : ι → PS R) :
    output 2 r (∑ i ∈ s, u i) = ∑ i ∈ s, output 2 r (u i) := by
  ext1 j
  simp only [output, coeff_mk, map_sum]

private lemma embed_coeff (F : R⟦X⟧⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (transpose _ (embed F)) =
      PowerSeries.map (scalar R⟦X⟧) (coeff n (transpose _ F)) := by
  ext1 y
  simp only [coeff_transpose, embed, coeff_map]

private lemma mapped (M B ρ ℓ : R) (f : Double (A R)) :
    mulFront M B ρ ℓ (pairMap f) = pairMap (f * embed (front M B ρ ℓ)) := by
  funext n r
  rw [mulFront, pairMap, mul_comm f, map_mul (transpose _), coeff_mul, coeff_mul, output_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_mk, embed_coeff, mul_comm (PowerSeries.map _ _), output_scalar, mul_comm]
  rfl

private theorem mapped_square (M B ρ ℓ : R) (f : Double (A R)) :
    mulFront M B ρ ℓ (mulFront M B ρ ℓ (pairMap f)) =
      pairMap (f * embed (front M B ρ ℓ)^2) := by
  rw [mapped, mapped, mul_assoc, pow_two]

variable [Algebra ℚ R] (M B ρ ℓ p E q : R)

private theorem mapped_rows :
    pairRows M B ρ ℓ p E q = pairMap (Clear.Ln M B ρ ℓ p E q 2) := by
  funext n r
  ext1 y; ext1 j
  rw [pairRows, coeff_mk, coeff_mk, Clear.piece_slice, coeff_transpose]
  rfl

theorem pairRows_local (n r : ℕ) :
    Decay.Localized (Decay.PoleGroup.factor (C (M+B)))
      (mulFront M B ρ ℓ (mulFront M B ρ ℓ (pairRows M B ρ ℓ p E q)) n r) := by
  rw [mapped_rows, mapped_square]
  exact localized_of_square M B ρ ℓ (Clear.bound M B ρ ℓ p E q) (Clear.poly M B ρ ℓ p E q) n r

end Turns.Reversal.ProjectionMoments.Pole.Explicit.Quadratic

