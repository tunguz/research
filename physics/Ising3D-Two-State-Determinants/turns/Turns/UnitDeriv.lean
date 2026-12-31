import Turns.WalkTrace
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # A distinguished transition in a closed walk

The derivative of a matrix power sums over choices of a marked transition.
Cyclicity gives the same trace for each choice. The calculation works over
the integers, before specializing the polynomial parameters.
-/

noncomputable section
namespace Turns.Walk

open Matrix MvPolynomial

section Mark

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  (M N : Matrix ι ι R)

/-- Replace one of the factors in a product of `n` copies of `M` by `N`. -/
private def mark : ℕ → Matrix ι ι R
  | 0 => 0
  | n + 1 => N * M ^ n + M * mark n

private theorem trace_mark (n k : ℕ) :
    (mark M N (n + 1) * M ^ k).trace = (n + 1) • (N * M ^ (n + k)).trace := by
  induction n generalizing k with
  | zero => simp [mark]
  | succ n ih =>
    rw [mark, add_mul, trace_add, Matrix.mul_assoc, ← pow_add,
      Matrix.mul_assoc, trace_mul_comm M, Matrix.mul_assoc, ← pow_succ,
      ih (k + 1), Nat.succ_add, succ_nsmul _ (n + 1), add_comm]
    rfl

end Mark

variable {σ : Type*} {R : Type*} [CommRing R]
  (T : Blocks (MvPolynomial σ R)) (j : σ)

private def diffBlocks : Blocks (MvPolynomial σ R) :=
  fun u v => (T u v).map (pderiv j)

private theorem pderiv_walks (n : ℕ) (i k : State) (d : Site) :
    pderiv j (walks T n i k d) =
      (mark (symbol T) (symbol (diffBlocks T j)) n i k).coeff d := by
  induction n generalizing i d with
  | zero => simp [walks, mark, apply_ite (pderiv j)]
  | succ n ih =>
    rw [walks, map_sum, mark, Matrix.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Matrix.mul_apply, Matrix.mul_apply, coeff_at_sum, coeff_at_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [pderiv_mul, ih, symbol, diffBlocks, Matrix.of_apply, Matrix.map_apply,
      AddMonoidAlgebra.coeff_single_mul_apply]
    rw [← walks_eq]
    rfl

/-- A variable appearing in just one transition differentiates the moment
to the return coefficient with that transition removed, times the length. -/
theorem pderiv_moment (a b : State)
    (h : ∀ i k : State, pderiv j (T i.1 k.1 i.2 k.2) = if i = a ∧ k = b then 1 else 0)
    (n : ℕ) :
    pderiv j (moment T (n + 1)) =
      (↑n + 1) * ((symbol T ^ n) b a).coeff (-step a.1) := by
  have hs : symbol (diffBlocks T j) = Matrix.single a b
      (AddMonoidAlgebra.single (step a.1) 1) := by
    ext i k : 1
    rw [symbol, Matrix.of_apply, diffBlocks, Matrix.map_apply, h, Matrix.single_apply]
    simp only [@eq_comm _ a i, @eq_comm _ b k]
    split
    · next hi => rw [hi.1]
    · rw [AddMonoidAlgebra.single_zero]
  have ht := trace_mark (symbol T) (symbol (diffBlocks T j)) n 0
  simp only [pow_zero, mul_one, Nat.add_zero, hs, Matrix.trace_single_mul, smul_eq_mul] at ht
  rw [moment_walks, map_sum]
  simp only [pderiv_walks, hs]
  rw [← coeff_at_sum]
  change (mark (symbol T) _ _).trace.coeff 0 = _
  rw [ht, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_zero]

end Turns.Walk
