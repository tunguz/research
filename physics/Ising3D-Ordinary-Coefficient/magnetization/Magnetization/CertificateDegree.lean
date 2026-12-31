import Magnetization.CertificateStabilization

/-!
# Finite-volume temperature degree

At order j in the activity, a configuration contributes at most 3j powers
of Y. The same bound survives Euler differentiation and formal division
by the partition function. This works even on a torus smaller than 2j + 1.
-/

noncomputable section

namespace Magnetization.Certificate

open Ising3D IsingGalois Polynomial
open scoped PowerSeries

private theorem configurations_degree {V : Type*} (T : Finset (Finset V))
    (E : Finset V → ℕ) (j : ℕ) :
    ((∑ S ∈ T, monomial S.card ((X : ℤ[X]) ^ (3 * S.card - E S))).coeff j).natDegree
      ≤ 3 * j := by
  rw [finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
  by_cases h : j = S.card
  · subst j
    rw [coeff_monomial_same, natDegree_X_pow]
    exact Nat.sub_le _ _
  · rw [coeff_monomial_of_ne _ h, natDegree_zero]
    exact Nat.zero_le _

/-- The formal Euler derivative divided by the original polynomial
preserves the temperature degree bound. -/
theorem log_degree {Q : (ℤ[X])[X]} (h0 : Q.coeff 0 = 1)
    (hQ : ∀ j, (Q.coeff j).natDegree ≤ 3 * j) (j : ℕ) :
    (logDerivCoeff Q j).natDegree ≤ 3 * j := by
  let P := X * derivative Q
  let U := (P : (ℤ[X])⟦X⟧) * PowerSeries.invOfUnit (Q : (ℤ[X])⟦X⟧) 1
  have hU : U * (Q : (ℤ[X])⟦X⟧) = (P : (ℤ[X])⟦X⟧) := by
    unfold U
    rw [mul_assoc, PowerSeries.invOfUnit_mul _ _ h0, mul_one]
  change (PowerSeries.coeff j U).natDegree ≤ _
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hP : (P.coeff j).natDegree ≤ 3 * j := by
      unfold P
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul, coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact hQ _
    have hh := congrArg (PowerSeries.coeff j) hU
    have hm : (j, 0) ∈ Finset.HasAntidiagonal.antidiagonal j := by simp
    rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hm, coeff_coe, coeff_coe,
      h0, mul_one] at hh
    rw [eq_sub_of_add_eq hh]
    refine (natDegree_sub_le _ _).trans (max_le hP ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun ⟨a,b⟩ hab ↦ ?_
    obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hab
    have hs : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    have ha : a < j := by
      by_contra! h
      exact hne (Prod.ext (show a = j by omega) (show b = 0 by omega))
    rw [coeff_coe]
    exact natDegree_mul_le.trans ((Nat.add_le_add (ih a ha) (hQ b)).trans (by omega))

theorem plus_degree (A : Finset Site) (j : ℕ) :
    (plusPolynomial A j).natDegree ≤ 3 * j := by
  refine (natDegree_smul_le _ _).trans (natDegree_map_le.trans
    (log_degree (Inner.boxQ_coeff_zero A) ?_ j))
  exact configurations_degree A.powerset (fun S ↦ (bonds S).card)

theorem torus_degree (L : ℕ) [NeZero L] (j : ℕ) :
    (newtonSum L j).natDegree ≤ 3 * j := by
  rw [newtonSum, natDegree_neg]
  refine (natDegree_smul_le _ _).trans (natDegree_map_le.trans
    (log_degree (Outer.Qpoly_coeff_zero (torusGraph L)) ?_ j))
  simp only [Qpoly, C_mul_X_pow_eq_monomial]
  exact configurations_degree Finset.univ (edgesIn (torusGraph L))

end Magnetization.Certificate
