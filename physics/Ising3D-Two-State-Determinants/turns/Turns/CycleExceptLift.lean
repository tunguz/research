import Turns.CycleExceptNorm

/-!
# The norm of the exceptional lift

In this lift each of the two diagonal labels has a row-constant
transition block. Its trace at order n is the nth power of the sum
of its six row phases. Counting the constant terms and using the
integer norm recurrence determines the coefficients through 36.
-/
noncomputable section
namespace Turns.CycleExcept

open Walk PowerSeries
variable {O : Type*} [CommRing O]

def weights (c i : O) : Fin 2 → O := ![(1-i)*c,(1+i)*c]

def constantBlock (r : Fin 2 → O) : Blocks O :=
  fun _ _ => Matrix.diagonal r

private def w (u : Ray) (r : O) : Laurent O :=
  AddMonoidAlgebra.single (step u) r

private def bundle (r : O) : Laurent O := ∑ u : Ray, w u r

private theorem symbol_entry (r : Fin 2 → O) (u v : Ray) (i j : Fin 2) :
    symbol (constantBlock r) (u,i) (v,j) = if i = j then w u (r i) else 0 := by
  simp only [constantBlock, symbol, Matrix.of_apply, Matrix.diagonal_apply]
  split <;> simp [w]

private theorem power_entry (r : Fin 2 → O) (u v : Ray) (i j : Fin 2) (n : ℕ) :
    (symbol (constantBlock r) ^ (n+1)) (u,i) (v,j) =
      if i = j then w u (r i) * bundle (r i) ^ n else 0 := by
  induction n generalizing u i with
  | zero => simp [symbol_entry]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [symbol_entry, ih, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split
    · rw [pow_succ', ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    · simp

private theorem trace_pow (r : Fin 2 → O) (n : ℕ) :
    (symbol (constantBlock r) ^ (n+1)).trace =
      bundle (r 0) ^ (n+1) + bundle (r 1) ^ (n+1) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, power_entry, ite_true, Fin.sum_univ_two, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [pow_succ' (bundle (r 0)), pow_succ' (bundle (r 1))]
  rfl

private theorem sum_rays :
    ∑ u : Ray, (AddMonoidAlgebra.single (step u) 1 : Laurent O) =
      Residue.steps O 1 + Residue.steps O (-1) := by
  apply PowerSeries.C_injective
  rw [← Residue.rayPhases_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  dsimp [Residue.rayPhases]
  congr 2
  funext j
  fin_cases a <;> fin_cases j <;> cases b <;> decide

private theorem bundle_pow (r : O) (n : ℕ) :
    (bundle r ^ n).coeff 0 = r ^ n * (Residue.closedWalks n : O) := by
  have h : bundle r =
      AddMonoidAlgebra.single 0 r * (Residue.steps O 1 + Residue.steps O (-1)) := by
    rw [← sum_rays, Finset.mul_sum, bundle]
    simp [w]
  rw [h, mul_pow, AddMonoidAlgebra.single_pow, smul_zero,
    AddMonoidAlgebra.coeff_single_zero_mul, Residue.cubic_walks]

theorem ghost_eq (c i : O) (hi : i^2 = -1) (n : ℕ) :
    -moment (constantBlock (weights c i)) (n+1) = c ^ (n+1) * (Residue.ghost (n+1) : O) := by
  rw [moment, trace_pow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, bundle_pow, bundle_pow,
    Residue.ghost_eq i hi (n+1) (Nat.succ_pos _)]
  simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  generalize n+1 = m
  ring

end Turns.CycleExcept
