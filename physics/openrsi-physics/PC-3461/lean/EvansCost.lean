import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compositional certificate for the sum of absolute coefficients.
It bounds all coefficients and values throughout the unit interval.
At the singular end, cancelling the first two coefficients gains u². -/
open Polynomial Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Evans.Pack

inductive Cost : ℝ[X] → ℝ → Prop
  | mono (a : ℝ) (i : ℕ) : Cost (C a * X^i) |a|
  | add {p q : ℝ[X]} {r s : ℝ} : Cost p r → Cost q s → Cost (p+q) (r+s)
  | le {p : ℝ[X]} {r s : ℝ} : Cost p r → r ≤ s → Cost p s

namespace Cost

variable {p q : ℝ[X]} {r s : ℝ}

theorem nonneg (h : Cost p r) : 0 ≤ r := by
  induction h with
  | mono => exact abs_nonneg _
  | add _ _ h k => exact add_nonneg h k
  | le _ h k => exact k.trans h

theorem coeff (h : Cost p r) (i : ℕ) : |p.coeff i| ≤ r := by
  induction h with
  | mono a n =>
    rw [coeff_C_mul_X_pow]
    split
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  | add _ _ h k => rw [coeff_add]; exact (abs_add_le _ _).trans (add_le_add h k)
  | le _ h k => exact k.trans h

theorem val (h : Cost p r) {t : ℝ} (ht : |t| ≤ 1) : |p.eval t| ≤ r := by
  induction h with
  | mono a n =>
    rw [eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  | add _ _ h k => rw [eval_add]; exact (abs_add_le _ _).trans (add_le_add h k)
  | le _ h k => exact k.trans h

theorem second (h : Cost p r) {t : ℝ} (ht : |t| ≤ 1) :
    |p.eval t - p.coeff 0 - p.coeff 1 * t| ≤ r * t^2 := by
  induction h with
  | mono a n =>
    simp only [eval_mul, eval_C, eval_pow, eval_X, coeff_C_mul_X_pow]
    rcases n with _|_|n
    · simp [show 0 ≤ |a| * t^2 by positivity]
    · simp [show 0 ≤ |a| * t^2 by positivity]
    · simp only [show (0:ℕ) ≠ n+2 by omega, show (1:ℕ) ≠ n+2 by omega, ite_false,
        sub_zero, zero_mul, abs_mul, abs_pow]
      rw [show |t| ^ n.succ.succ = |t| ^ n * |t|^2 by rw [← pow_add], sq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)) (sq_nonneg t)
  | @add p q a b _ _ h k =>
    rw [eval_add, coeff_add, coeff_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h k)
  | le _ h k => exact k.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem square (h : Cost p r) (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0)
    {t : ℝ} (ht : |t| ≤ 1) : |p.eval t| ≤ r * t^2 := by
  simpa [h0, h1] using h.second ht

theorem constant (a : ℝ) : Cost (C a) |a| := by simpa using mono a 0

theorem const_le {a : ℝ} (h : |a| ≤ r) : Cost (C a) r := (constant a).le h

theorem zero : Cost 0 0 := by simpa using constant 0

theorem one : Cost 1 1 := by simpa using constant 1

theorem var : Cost X 1 := by simpa using mono 1 1

theorem neg (h : Cost p r) : Cost (-p) r := by
  induction h with
  | mono a i => simpa using mono (-a) i
  | add _ _ h k => rw [neg_add]; exact h.add k
  | le _ h k => exact k.le h

theorem sub (h : Cost p r) (k : Cost q s) : Cost (p-q) (r+s) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Cost p r) (k : Cost q s) : Cost (p*q) (r*s) := by
  induction h with
  | mono a i =>
    induction k with
    | mono b j =>
      rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← abs_mul]
      exact mono _ _
    | add _ _ h k => rw [mul_add, mul_add]; exact h.add k
    | le _ h k => exact k.le (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  | add _ _ h k => rw [add_mul, add_mul]; exact h.add k
  | le _ h j => exact j.le (mul_le_mul_of_nonneg_right h k.nonneg)

theorem pow (h : Cost p r) (n : ℕ) : Cost (p^n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {ι : Type} (s : Finset ι) {p : ι → ℝ[X]} {r : ι → ℝ}
    (h : ∀ i ∈ s, Cost (p i) (r i)) : Cost (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem many {ι : Type} (s : Finset ι) {p : ι → ℝ[X]} {r : ℝ}
    (h : ∀ i ∈ s, Cost (p i) r) : Cost (∑ i ∈ s, p i) (s.card*r) := by
  simpa only [sum_const, nsmul_eq_mul] using sum s (r := fun _ => r) h

theorem twenty {p : Fin 20 → ℝ[X]} {r : ℝ}
    (h : ∀ i, Cost (p i) r) : Cost (∑ i, p i) (20*r) := by
  simpa using many univ (fun i _ => h i)

end Cost
#print axioms Cost.mul
#print axioms Cost.square
#print axioms Cost.twenty
end PC3461.Evans.Pack
