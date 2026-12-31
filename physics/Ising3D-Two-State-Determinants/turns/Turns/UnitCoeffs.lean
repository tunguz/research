import Turns.UnitBlocks
import Turns.UnitIntegral
import Turns.UnitParity

/-! # The independent-turn unit over the integral polynomial ring -/

noncomputable section
namespace Turns.Unit

open Walk MvPolynomial

/-- Coefficients of the integral unit with logarithmic derivative
`-∑ n ≥ 1, moment T n * X^(n-1)`. -/
def unit : ℕ → Poly := (exists_unit T).choose

@[simp] theorem unit_zero : unit 0 = 1 := (exists_unit T).choose_spec.1

theorem unit_rec (n : ℕ) : ((n+1 : ℕ) : Poly) * unit (n+1) =
    ∑ k ∈ Finset.range (n+1), -moment T (k+1) * unit (n-k) :=
  (exists_unit T).choose_spec.2 n

theorem unit_odd (n : ℕ) (h : n % 2 = 1) : unit n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : (↑(n+1 : ℕ) : Poly) ≠ 0)
      rw [unit_rec, mul_zero]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      by_cases he : (k+1) % 2 = 1
      · rw [moment_odd _ _ he, neg_zero, zero_mul]
      · rw [ih (n-k) (by omega) (by omega), mul_zero]

theorem moment_T_two : moment T 2 = 0 := moment_two _

@[simp] theorem unit_two : unit 2 = 0 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 1) : (↑(1+1 : ℕ) : Poly) ≠ 0)
  rw [unit_rec 1, mul_zero, Finset.sum_range_succ]
  simp [moment_T_two, moment_odd T 1 (by decide)]

/-- The first `n` nontrivial coefficient polynomials, starting with the plaquette. -/
def F (n : ℕ) (i : Fin n) : Poly := unit (2*i.val+4)

end Turns.Unit
