import Ising.PaperII.Results.Definitions.Model

/-!
# Coefficient bounds from a zero-free activity disk

The logarithmic derivative in §5 has a formal partial fraction expansion.
Linear factors can be handled before the leading coefficient is restored,
so there is no need for a monicity or full-degree hypothesis.
-/
noncomputable section

namespace Magnetization.Certificate.Outer

open Polynomial
open scoped PowerSeries

/-- The expansion of X / (X - r) about zero. -/
private def pole (r : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n ↦ if n = 0 then 0 else -(r⁻¹ ^ n))

private theorem pole_mul {r : ℂ} (hr : r ≠ 0) :
    pole r * ((X - C r : ℂ[X]) : ℂ⟦X⟧) = PowerSeries.X := by
  rw [coe_sub, coe_X, coe_C, mul_sub]
  ext n
  rcases n with _ | n
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, pole]
  · have h := PowerSeries.coeff_mul_X_pow (pole r) 1 n
    rw [pow_one] at h
    rw [map_sub, h, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
    simp only [pole, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false, pow_succ _ n,
      neg_mul, mul_assoc, inv_mul_cancel₀ hr, mul_one]
    by_cases hn : n = 0 <;> simp [hn]

private theorem poles_mul (S : Multiset ℂ) (hS : ∀ r ∈ S, r ≠ 0) :
    (S.map pole).sum * (((S.map (X - C ·)).prod : ℂ[X]) : ℂ⟦X⟧) =
      ((X * derivative (S.map (X - C ·)).prod : ℂ[X]) : ℂ⟦X⟧) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    have hp := pole_mul (hS r (Multiset.mem_cons_self ..))
    have ht := ih (fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      map_sub, derivative_X, derivative_C, sub_zero, one_mul, coe_mul, coe_add]
    rw [coe_mul] at ht
    rw [add_mul, ← mul_assoc, hp, mul_left_comm (S.map pole).sum, ht, coe_X]
    ring

/-- Exact Newton sum, with every zero counted with its multiplicity. -/
theorem logDerivCoeff_eq_sum (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) {j : ℕ} (hj : 0 < j) :
    IsingGalois.logDerivCoeff Q j = -(Q.roots.map (fun r ↦ r⁻¹ ^ j)).sum := by
  have hn : ∀ r ∈ Q.roots, r ≠ 0 := by
    rintro r hr rfl
    have hz : Q.eval 0 = 0 := isRoot_of_mem_roots hr
    rw [coeff_zero_eq_eval_zero, hz] at hQ
    exact zero_ne_one hQ
  have h : (Q.roots.map pole).sum * (Q : ℂ⟦X⟧) = ((X * derivative Q : ℂ[X]) : ℂ⟦X⟧) := by
    have hp := poles_mul Q.roots hn
    conv_lhs => rhs; rw [(IsAlgClosed.splits Q).eq_prod_roots]
    conv_rhs => rw [(IsAlgClosed.splits Q).eq_prod_roots]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, coe_mul, mul_left_comm, hp]
    simp only [coe_mul]
    ring
  have hI : (Q : ℂ⟦X⟧) * PowerSeries.invOfUnit (Q : ℂ⟦X⟧) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [constantCoeff_coe, hQ]; rfl)
  rw [IsingGalois.logDerivCoeff, ← h, mul_assoc, hI, mul_one, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, pole, PowerSeries.coeff_mk, hj.ne', ite_false, Multiset.sum_map_neg]

private theorem norm_powers_sum (S : Multiset ℂ) (j : ℕ) (H : ℝ)
    (hS : ∀ r ∈ S, Real.exp (-H) ≤ ‖r‖) :
    ‖(S.map (fun r ↦ r⁻¹ ^ j)).sum‖ ≤ (S.card : ℝ) * Real.exp (j * H) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons r S ih =>
    have hr := hS r (Multiset.mem_cons_self ..)
    have hr' := (inv_le_inv₀ ((Real.exp_pos _).trans_le hr) (Real.exp_pos _)).mpr hr
    rw [Real.exp_neg, inv_inv] at hr'
    have h₁ : ‖r⁻¹ ^ j‖ ≤ Real.exp (j * H) := by
      rw [norm_pow, norm_inv, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) hr' _
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((S.card : ℝ) * _)]
    exact (norm_add_le _ _).trans (add_le_add h₁ (ih (fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz))))

/-- A zero-free disk bounds every positive-order activity coefficient. -/
theorem logDerivCoeff_bound (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (H : ℝ)
    (hfree : ∀ z : ℂ, ‖z‖ < Real.exp (-H) → Q.eval z ≠ 0) {j : ℕ} (hj : 0 < j) :
    ‖IsingGalois.logDerivCoeff Q j‖ ≤ (Q.natDegree : ℝ) * Real.exp (j * H) := by
  rw [logDerivCoeff_eq_sum Q hQ hj, norm_neg, (IsAlgClosed.splits Q).natDegree_eq_card_roots]
  exact norm_powers_sum _ _ _ (fun r hr ↦ le_of_not_gt (fun h ↦ hfree r h (isRoot_of_mem_roots hr)))

end Magnetization.Certificate.Outer
