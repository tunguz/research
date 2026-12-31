import Turns.Walk

noncomputable section
namespace Turns.Walk
open Matrix

variable {R : Type*} [CommRing R]

theorem coeff_at_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent R) (p : Site) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  rw [AddMonoidAlgebra.coeff_sum]
  exact map_sum (Finsupp.applyAddHom p : (Site →₀ R) →+ R) _ _

theorem walks_eq (T : Blocks R) (n : ℕ) (i j : State) (p : Site) :
    ((symbol T ^ n) i j).coeff p = walks T n i j p := by
  induction n generalizing i p with
  | zero =>
    rw [pow_zero, Matrix.one_apply, walks]
    by_cases h : i = j
    · simp [h, AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]
    · simp [h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, coeff_at_sum, walks]
    apply Finset.sum_congr rfl
    intro k _
    simp only [symbol, Matrix.of_apply, AddMonoidAlgebra.coeff_single_mul_apply]
    rw [← ih]
    rfl

theorem moment_walks (T : Blocks R) (n : ℕ) :
    moment T n = ∑ i, walks T n i i 0 := by
  unfold moment Matrix.trace
  rw [coeff_at_sum]
  simp only [Matrix.diag_apply, walks_eq]

end Turns.Walk
