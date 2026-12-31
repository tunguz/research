import Magnetization.CertificateLogDeriv

/-!
# Recovering a zero-free disk from all coefficient bounds

Given a hypothetical interior root z, consider the multiset of ratios z/r
over the roots r. Its power sums tend to zero, so all polynomially weighted
power sums do too. A polynomial vanishing at all ratios except 1 then
isolates the positive multiplicity of z. This finite argument also handles
repeated roots.
-/

noncomputable section
namespace Magnetization.Certificate.Outer

open Filter Polynomial
open scoped Topology

private theorem weighted_decay (S : Multiset ℂ)
    (hs : Tendsto (fun j : ℕ ↦ (S.map (fun x ↦ x ^ j)).sum) atTop (𝓝 0))
    (P : ℂ[X]) :
    Tendsto (fun j : ℕ ↦ (S.map (fun x ↦ P.eval x * x ^ j)).sum) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P R hp hr =>
    have h := hp.add hr
    rw [add_zero] at h
    apply h.congr
    intro n
    simp only [eval_add, add_mul, Multiset.sum_map_add]
  | monomial k c =>
    have h := (hs.comp (tendsto_add_atTop_nat k)).const_mul c
    rw [mul_zero] at h
    apply h.congr
    intro n
    simp only [Function.comp_apply, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x _ ↦ ?_))
    rw [eval_monomial, pow_add]
    ring

private theorem count_one (S : Multiset ℂ) (c : ℂ) :
    (S.map (fun x ↦ if x = 1 then c else 0)).sum = (S.count 1 : ℂ) * c := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    by_cases hx : x = 1
    · simp [hx, ih, add_mul, add_comm]
    · simp [hx, Ne.symm hx, ih]

/-- A decaying sequence of power sums cannot contain a stationary unit term. -/
theorem one_notMem_of_powerSum_tendsto_zero (S : Multiset ℂ)
    (hs : Tendsto (fun j : ℕ ↦ (S.map (fun x ↦ x ^ j)).sum) atTop (𝓝 0)) :
    1 ∉ S := by
  intro hmem
  let P : ℂ[X] := ∏ x ∈ S.toFinset.erase 1, (X - C x)
  have hp : P.eval 1 ≠ 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (Finset.mem_erase.mp hx).1.symm
  have hc (n : ℕ) : (S.map (fun x ↦ P.eval x * x ^ n)).sum = (S.count 1 : ℂ) * P.eval 1 := by
    rw [← count_one]
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun x hx ↦ ?_))
    by_cases h : x = 1
    · simp [h]
    · have hz : P.eval x = 0 := by
        unfold P
        rw [eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Multiset.mem_toFinset.mpr hx⟩) ?_
        simp
      rw [hz, zero_mul, ite_eq_right h]
  have ht := weighted_decay S hs P
  have he : (S.count 1 : ℂ) * P.eval 1 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr (fun n ↦ (hc n).symm)) ht
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Multiset.count_ne_zero.mpr hmem)) hp he

/-- The converse from §5 permits a fixed prefactor D, for instance the
volume of the graph. -/
theorem zero_free_of_logDerivCoeff_bound (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (H D : ℝ)
    (hb : ∀ j : ℕ, 0 < j → ‖IsingGalois.logDerivCoeff Q j‖ ≤ D * Real.exp (j * H))
    (z : ℂ) (hz : ‖z‖ < Real.exp (-H)) : Q.eval z ≠ 0 := by
  intro hroot
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hroot
    rw [coeff_zero_eq_eval_zero, hroot] at hQ
    exact zero_ne_one hQ
  have hne : Q ≠ 0 := fun h ↦ by simp [h] at hQ
  let S := Q.roots.map (fun r ↦ z * r⁻¹)
  have hmem : 1 ∈ S :=
    Multiset.mem_map.mpr ⟨z, (mem_roots hne).mpr hroot, mul_inv_cancel₀ hz0⟩
  refine one_notMem_of_powerSum_tendsto_zero S ?_ hmem
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos H)] at hz
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hz).const_mul D
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop 0] with j hj
  have h := hb j hj
  rw [logDerivCoeff_eq_sum Q hQ hj, norm_neg, Real.exp_natCast_mul] at h
  simp only [S, Multiset.map_map, Function.comp_apply, mul_pow, Multiset.sum_map_mul_left,
    norm_mul, norm_pow]
  calc
    _ ≤ ‖z‖ ^ j * (D * Real.exp H ^ j) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- A disk is zero-free exactly when the corresponding degree-weighted
coefficient bounds hold. D can also be a larger bound, such as the
number of sites, if specialization reduces the degree. -/
theorem zero_free_iff_logDerivCoeff_bound (Q : ℂ[X]) (hQ : Q.coeff 0 = 1)
    (H D : ℝ) (hD : (Q.natDegree : ℝ) ≤ D) :
    (∀ z : ℂ, ‖z‖ < Real.exp (-H) → Q.eval z ≠ 0) ↔
      ∀ j : ℕ, 0 < j → ‖IsingGalois.logDerivCoeff Q j‖ ≤ D * Real.exp (j * H) :=
  ⟨fun hf _ hj ↦ (logDerivCoeff_bound Q hQ H hf hj).trans
    (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le),
    zero_free_of_logDerivCoeff_bound Q hQ H D⟩

end Magnetization.Certificate.Outer
