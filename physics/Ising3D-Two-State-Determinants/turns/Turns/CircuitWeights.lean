import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Weighted valuations on power series

The valuation of a nonzero coefficient in degree `n` increases by `n * w`
when substituting a variable of valuation `w`.
-/

open Finset PowerSeries

namespace Turns.Circuit

/-- A unique term of lowest weighted order, with its degree and exact order. -/
structure Initial (p : ℕ) (F : PowerSeries ℚ) (w e : ℚ) (d : ℕ) : Prop where
  nonzero : coeff d F ≠ 0
  exactVal : (padicValRat p (coeff d F) : ℚ) + d * w = e
  other : ∀ n, n ≠ d → coeff n F ≠ 0 → e < (padicValRat p (coeff n F) : ℚ) + n * w

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℚ} {w e : ℚ}

/-- A strict lower bound persists in a nonzero sum. -/
theorem valuation_sum_gt (h : ∀ i ∈ s, f i ≠ 0 → e < (padicValRat p (f i) : ℚ))
    (hs : ∑ i ∈ s, f i ≠ 0) : e < (padicValRat p (∑ i ∈ s, f i) : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs ⊢
    specialize ih (fun j hj => h j (mem_insert_of_mem hj))
    specialize h i (mem_insert_self _ _)
    by_cases hf : f i = 0
    · rw [hf, zero_add] at hs ⊢
      exact ih hs
    by_cases hz : ∑ i ∈ s, f i = 0
    · rw [hz, add_zero]
      exact h hf
    have hh := padicValRat.min_le_padicValRat_add (p := p) hs
    exact (lt_min (h hf) (ih hz)).trans_le (by exact_mod_cast hh)

/-- No cancellation is possible at a unique strictly lowest term. -/
theorem valuation_sum_exact {i : ι} (hi : i ∈ s) (hn : f i ≠ 0)
    (he : (padicValRat p (f i) : ℚ) = e)
    (h : ∀ j ∈ s, j ≠ i → f j ≠ 0 → e < (padicValRat p (f j) : ℚ)) :
    ∑ j ∈ s, f j ≠ 0 ∧ (padicValRat p (∑ j ∈ s, f j) : ℚ) = e := by
  classical
  rw [← add_sum_erase s f hi]
  by_cases hz : ∑ j ∈ s.erase i, f j = 0
  · rw [hz, add_zero]
    exact ⟨hn, he⟩
  have hlt := valuation_sum_gt (p := p) (e := e)
    (fun j hj => h j (mem_of_mem_erase hj) (ne_of_mem_erase hj)) hz
  rw [← he] at hlt
  have hl : padicValRat p (f i) < padicValRat p (∑ j ∈ s.erase i, f j) := by exact_mod_cast hlt
  have hne : f i + ∑ j ∈ s.erase i, f j ≠ 0 := by
    intro heq
    rw [eq_neg_of_add_eq_zero_left heq, padicValRat.neg] at hl
    exact lt_irrefl _ hl
  exact ⟨hne, by rw [padicValRat.add_eq_of_lt hne hn hz hl, he]⟩

variable {F G : PowerSeries ℚ} {d t : ℕ} {a : ℚ}

omit [Fact p.Prime] in
theorem Initial.bound (h : Initial p F w e d) {n : ℕ} (hn : coeff n F ≠ 0) :
    e ≤ (padicValRat p (coeff n F) : ℚ) + n * w := by
  by_cases he : n = d
  · exact he.symm ▸ h.exactVal.ge
  exact (h.other _ he hn).le

/-- Multiplication adds both the degree and the weighted order of a unique
lowest term. The antidiagonal in degree `d+t` has one lowest summand. -/
theorem Initial.mul (h : Initial p F w e d) (g : Initial p G w a t) :
    Initial p (F * G) w (e + a) (d + t) := by
  let f : ℕ × ℕ → ℚ := fun ij => coeff ij.1 F * coeff ij.2 G
  have hgt (n : ℕ) (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal n)
      (hne : ij ≠ (d,t)) (hf : f ij ≠ 0) :
      e + a - n * w < (padicValRat p (f ij) : ℚ) := by
    unfold f at hf ⊢
    have hi := left_ne_zero_of_mul hf
    have hj := right_ne_zero_of_mul hf
    rw [show n = ij.1 + ij.2 from (mem_antidiagonal.mp hij).symm, Nat.cast_add,
      padicValRat.mul hi hj, Int.cast_add, add_mul]
    by_cases hd : ij.1 = d
    · have ht : ij.2 ≠ t := fun ht => hne (Prod.ext hd ht)
      linarith only [h.bound hi, g.other _ ht hj]
    · linarith only [h.other _ hd hi, g.bound hj]
  have he : (padicValRat p (f (d,t)) : ℚ) = e + a - (d + t : ℕ) * w := by
    unfold f
    rw [padicValRat.mul h.nonzero g.nonzero, Int.cast_add, Nat.cast_add, add_mul]
    linarith only [h.exactVal, g.exactVal]
  have hsum := valuation_sum_exact (f := f) (i := (d,t)) (mem_antidiagonal.mpr rfl)
    (mul_ne_zero h.nonzero g.nonzero) he (hgt (d+t))
  constructor
  · rw [coeff_mul]
    exact hsum.1
  · rw [coeff_mul]
    exact eq_sub_iff_add_eq.mp hsum.2
  · intro n hn hf
    rw [coeff_mul] at hf ⊢
    apply sub_lt_iff_lt_add.mp
    refine valuation_sum_gt (f := f) (fun ij hij => hgt n ij hij ?_) hf
    rintro rfl
    exact hn (mem_antidiagonal.mp hij).symm

theorem Initial.pow (h : Initial p F w e d) (k : ℕ) :
    Initial p (F ^ k) w (k * e) (k * d) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    constructor
    · simp
    · simp
    · intro n hn hz
      simp [coeff_one, hn] at hz
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact ih.mul h

end Turns.Circuit
