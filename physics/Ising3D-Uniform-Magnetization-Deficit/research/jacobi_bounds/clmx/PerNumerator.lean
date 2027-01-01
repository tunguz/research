import PerLiftDef
import NonzeroQFT.Griffiths

/-! Domination of a signed, unnormalized spin sum by the same sum with
absolute couplings. This uses the finite expansion in NonzeroQFT.Griffiths. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit FiniteSpin

private theorem insert_interaction {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (S : Finset E) (term : E → V → ℕ) (k : E → ℝ) (e : E) (he : e ∉ S) (p : V → ℕ) :
    numerator (insert e S) term k p =
      Real.cosh (k e) * numerator S term k p +
      Real.sinh (k e) * numerator S term k (p + term e) := by
  unfold numerator
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [boltzmann, Finset.sum_insert he, Real.exp_add, exp_mul_monomial, monomial_add,
    boltzmann]
  ring

/-- Replacing each coupling by its absolute value bounds the absolute value
of every unnormalized moment, including the partition function at p = 0. -/
theorem numerator_bound {V E : Type} [Fintype V] [DecidableEq V]
    (S : Finset E) (term : E → V → ℕ) (k K : E → ℝ)
    (hk : ∀ e ∈ S, |k e| = K e) (p : V → ℕ) :
    |numerator S term k p| ≤ numerator S term K p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty =>
    have heq : numerator ∅ term k p = numerator ∅ term K p := by
      simp [numerator, boltzmann]
    rw [heq, abs_of_nonneg (numerator_nonneg ∅ term K (by simp) p)]
  | insert e S he ih =>
    have hS : ∀ i ∈ S, |k i| = K i :=
      fun i hi => hk i (Finset.mem_insert_of_mem hi)
    have hE := hk e (Finset.mem_insert_self e S)
    rw [insert_interaction S term k e he, insert_interaction S term K e he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _), Real.abs_sinh, ← hE,
      Real.cosh_abs]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih hS _) (Real.cosh_pos _).le)
      (mul_le_mul_of_nonneg_left (ih hS _) (Real.sinh_nonneg_iff.mpr (abs_nonneg _)))

end Ising3D.Per
