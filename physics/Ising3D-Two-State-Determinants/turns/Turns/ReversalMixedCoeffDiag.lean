import Turns.ReversalMixedCoeff
import Turns.ReversalMixedCandidateDiagonal
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Weighted diagonal for the three small variables

The images of the three formal variables are multiples of one grading
variable. Each coefficient of the specialization is a finite sum, valid
in any commutative ring.
-/
noncomputable section
namespace Turns.Projection.Mixed
open PowerSeries Finset ReversalMixed.CandidateFactors

variable {R : Type*} [CommRing R]

private theorem scaleC (x a : R) : rescale x (C a) = C a := by
  ext1 n
  rw [coeff_rescale,coeff_C]
  split
  · subst n; simp
  · simp

private def diag2 (x : R) : R⟦X⟧⟦X⟧ →+* R⟦X⟧ :=
  (diag R).comp (rescale (C x))

private theorem diag2_X (x : R) : diag2 x X = X * C x := by
  rw [diag2,RingHom.comp_apply,rescale_X,map_mul,diag_C,diag_X,mul_comm]

private theorem diag2_C (x : R) (f : R⟦X⟧) : diag2 x (C f) = f := by
  rw [diag2,RingHom.comp_apply,scaleC,diag_C]

private theorem diag2_coeff (x : R) (f : R⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (diag2 x f) = ∑ i ∈ antidiagonal n, x^i.1 * coeff i.2 (coeff i.1 f) := by
  rw [diag2,RingHom.comp_apply,diag_coeff,← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap,Prod.snd_swap,coeff_rescale,← map_pow,coeff_C_mul]

def diag3 (x y z : R) : R⟦X⟧⟦X⟧⟦X⟧ →+* R⟦X⟧ :=
  (diag2 x).comp (PowerSeries.map ((diag2 y).comp (PowerSeries.map (rescale z))))

@[simp] theorem diag3_X (x y z : R) : diag3 x y z X = X * C x := by
  rw [diag3,RingHom.comp_apply,map_X,diag2_X]

@[simp] theorem diag3_CX (x y z : R) : diag3 x y z (C X) = X * C y := by
  rw [diag3,RingHom.comp_apply,map_C,diag2_C,RingHom.comp_apply,map_X,diag2_X]

@[simp] theorem diag3_CCX (x y z : R) : diag3 x y z (C (C X)) = X * C z := by
  rw [diag3,RingHom.comp_apply,map_C,diag2_C,RingHom.comp_apply,map_C,diag2_C,
    rescale_X,mul_comm]

@[simp] theorem diag3_CCC (x y z r : R) : diag3 x y z (C (C (C r))) = C r := by
  rw [diag3,RingHom.comp_apply,map_C,diag2_C,RingHom.comp_apply,map_C,diag2_C,scaleC]

theorem diag3_coeff (x y z : R) (f : R⟦X⟧⟦X⟧⟦X⟧) (n : ℕ) :
    coeff n (diag3 x y z f) =
      ∑ i ∈ antidiagonal n, ∑ j ∈ antidiagonal i.2,
        (x^i.1 * y^j.1 * z^j.2) * coeff j.2 (coeff j.1 (coeff i.1 f)) := by
  simp only [diag3,RingHom.comp_apply,diag2_coeff,coeff_map,coeff_rescale,mul_sum,mul_assoc]

end Turns.Projection.Mixed
