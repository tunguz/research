import Turns.CycleTraceAxisSeries
import Turns.CycleTraceKernel

/-! Integral Taylor expansion of the marked and unmarked axis kernels. -/
noncomputable section
namespace Turns.Leading.TraceWord
open PowerSeries
open scoped LaurentPolynomial Polynomial

def diagonalMarked (dagger : Bool) (n m : ℕ) : ℤ⟦X⟧ :=
  if dagger then
    -2 * pairedAxes ℤ (n-1) n m + pairedAxes ℤ n n m + pairedAxes ℤ (n+1) (n+1) m
  else pairedAxes ℤ n n m

theorem expand_axisPart (dagger : Bool) (n m : ℕ) (h : dagger = true → 0 < n) :
    Decay.expand (axisPart dagger n m) = diagonalMarked dagger n m := by
  cases dagger
  · exact expand_axisCT ℤ n m
  specialize h rfl
  simp only [axisPart, diagonalMarked, ↓reduceIte, axisCTDeriv, map_add, map_mul,
    map_neg, map_ofNat, expand_axisCT]
  have ht : Decay.expand (LaurentPolynomial.T (-1)) * (1-X : ℤ⟦X⟧) = 1 := by
    rw [Decay.expand, LaurentPolynomial.eval₂_T, zpow_neg, zpow_one]
    exact (Decay.tauUnit ℤ).inv_val
  congr 2
  rw [pairedAxes, pairedAxes, show n = n-1+1 from by omega]
  rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc, ← mul_assoc, mul_assoc (-2 : ℤ⟦X⟧), ht,
    mul_one, mul_assoc]

theorem expand_integrate (dagger : Bool) (n : ℕ) (p : Phase) (h : dagger = true → 0 < n) :
    Decay.expand (integrate dagger n p) =
      p.sum (fun m c => ↑(c.comp (1-Polynomial.X)) * diagonalMarked dagger n m) := by
  simp only [integrate, Polynomial.sum_def, map_sum, map_mul, Decay.expand_toLaurent,
    expand_axisPart dagger n _ h]

end Turns.Leading.TraceWord
