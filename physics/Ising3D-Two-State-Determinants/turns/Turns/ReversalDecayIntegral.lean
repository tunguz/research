import Turns.ReversalDecayWeighted
import Turns.ReversalProjectionMomentsSector

/-!
# Integrality of all four projected Euler derivatives

The thermal exponent left after shifting is the original thermal exponent
minus the two moment indices. Each of the three products is integral, so
the full derivative admits reduction without any logarithmic denominator.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Input.Formula RepeatDegree

variable {R : Type*} [CommRing R] [Algebra ℚ R] (S : Subring R)
    {M B ρ ℓ p E q : R} (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
    (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)

include hM hB hρ hℓ hp hE hq

theorem piece_integral (m n r j a : ℕ) :
    (a:R) * coeff (a+(r+j)) (piece M B ρ ℓ p E q m r n j) ∈ S := by
  rw [piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose]
  exact weighted_shift S (graded_constant _) (graded_integral S hM hB hρ hℓ hp hE hq)
    m n r j a

theorem nonnegative_integral (N m : ℕ) :
    X * d⁄dX (nonnegative M B ρ ℓ p E q N m) ∈ psRing S := by
  apply mem_psRing.mpr
  intro a
  rw [show X * d⁄dX (nonnegative M B ρ ℓ p E q N m) =
        (Diff.eu S).d (nonnegative M B ρ ℓ p E q N m) from rfl,
    Diff.coeff_eu,coeff_nonnegative,Finset.mul_sum]
  apply S.sum_mem
  intro i _
  rw [mul_left_comm]
  exact S.mul_mem (S.pow_mem hρ _) (piece_integral S hM hB hρ hℓ hp hE hq
    m i.1.1 i.1.2 i.2 a)

end Turns.Reversal.ProjectionMoments.Pole.Explicit
