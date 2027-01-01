import PerNumerator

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

/-- An upper bound on the absolute couplings bounds every unnormalized spin moment. -/
theorem num_bound_le {V E : Type} [Fintype V] [DecidableEq V]
    (S : Finset E) (term : E → V → ℕ) (k K : E → ℝ)
    (hk : ∀ e ∈ S, |k e| ≤ K e) (p : V → ℕ) :
    |numerator S term k p| ≤ numerator S term K p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => exact numerator_bound ∅ term k K (by simp) p
  | insert e S he ih =>
    have hS : ∀ i ∈ S, |k i| ≤ K i :=
      fun i hi => hk i (Finset.mem_insert_of_mem hi)
    have hE := hk e (Finset.mem_insert_self e S)
    rw [insert_interaction S term k e he, insert_interaction S term K e he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.cosh_pos _), Real.abs_sinh]
    exact add_le_add
      (mul_le_mul (Real.cosh_le_cosh.mpr (hE.trans (le_abs_self _)))
        (ih hS _) (abs_nonneg _) (Real.cosh_pos _).le)
      (mul_le_mul (Real.sinh_le_sinh.mpr hE) (ih hS _) (abs_nonneg _)
        (Real.sinh_nonneg_iff.mpr ((abs_nonneg _).trans hE)))

end Ising3D.Per
