import Turns.ReversalStraightTaylorTrace
import Turns.ReversalStraightConvBase

/-! # From polynomial multiplication to the six-coordinate convolution -/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open Infinity Finset

abbrev idx : Exp ≃ (Fin 6 →₀ ℕ) := Finsupp.equivFunOnFinite.symm

theorem idx_add (a b : Exp) : idx (a+b) = idx a + idx b := by
  ext i
  rfl

theorem idx_zero : idx 0 = 0 := by ext i; rfl

theorem idx_mul {R : Type*} [CommRing R] (P Q : MvPolynomial (Fin 6) R) (d : Exp) :
    (P * Q).coeff (idx d) =
      ∑ ab ∈ expPairs d, P.coeff (idx ab.1) * Q.coeff (idx ab.2) := by
  rw [MvPolynomial.coeff_mul]
  symm
  refine sum_bij' (fun ab _ => (idx ab.1,idx ab.2))
    (fun ij _ => (idx.symm ij.1, idx.symm ij.2)) ?_ ?_ ?_ ?_ ?_
  · intro ab h
    rw [HasAntidiagonal.mem_antidiagonal,mem_expPairs.mp h,idx_add]
  · intro ij h
    rw [mem_expPairs,← idx.injective.eq_iff,idx_add,idx.apply_symm_apply,idx.apply_symm_apply]
    exact (HasAntidiagonal.mem_antidiagonal.mp h).symm
  · intro ab _
    simp only [idx.symm_apply_apply]
  · intro ij _
    simp only [idx.apply_symm_apply]
  · intro ab _
    rfl

end Turns.Reversal.Straight.Taylor
