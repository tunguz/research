import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The constant term of a logarithm with one contributing relation

The Laurent exponents live in the additive group `κ → ℤ`. Thus all Laurent operations
are ordinary group-algebra operations, while `PowerSeries` tracks the positive degrees.
-/

noncomputable section

namespace Turns.Circuit

open PowerSeries

variable {ι κ K : Type*} [Field K] [Fintype ι]

private abbrev Laurent (κ K : Type*) [Field K] := AddMonoidAlgebra K (κ → ℤ)

private def ct : Laurent κ K →+ K where
  toFun p := p.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The nonconstant terms, with signs chosen so that the full series is `1 - terms`. -/
def terms (d : ι → ℕ) (u : ι → κ → ℤ) (c : ι → K) :
    PowerSeries (AddMonoidAlgebra K (κ → ℤ)) :=
  ∑ i, C (AddMonoidAlgebra.single (u i) (c i)) * X ^ d i

open scoped Classical in
private lemma ct_prod (d : ι → ℕ) (u : ι → κ → ℤ) (c : ι → K) (b : ι → ℕ) (m : ℕ) :
    ct (coeff m ((Nat.multinomial Finset.univ b : PowerSeries (Laurent κ K)) *
        ∏ i, (C (AddMonoidAlgebra.single (u i) (c i)) * X ^ d i) ^ b i)) =
      (Nat.multinomial Finset.univ b : K) *
        (if (∑ i, b i * d i) = m ∧ (∀ j, ∑ i, (b i : ℤ) * u i j = 0)
         then ∏ i, c i ^ b i else 0) := by
  simp only [coeff_natCast_mul, mul_pow, ← map_pow, AddMonoidAlgebra.single_pow,
    ← pow_mul' X, Finset.prod_mul_distrib, ← map_prod, AddMonoidAlgebra.prod_single,
    Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
  change (_ * _ : Laurent κ K).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_natCast_mul]
  have hu : (∑ i, b i • u i) = 0 ↔ ∀ j, ∑ i, (b i : ℤ) * u i j = 0 := by
    rw [funext_iff]
    simp [Finset.sum_apply, nsmul_eq_mul]
  by_cases hm : (∑ i, b i * d i) = m
  · rw [ite_eq_left hm.symm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [hm, true_and, hu]
  · simp [hm, Ne.symm hm]

variable [Algebra ℚ K]

/-- The coefficient of `t^m z^0` in `log(1 - ∑ cᵢ t^dᵢ z^uᵢ)`. -/
def ctLog (d : ι → ℕ) (u : ι → κ → ℤ) (c : ι → K) (m : ℕ) : K :=
  ct (coeff m (logOf (1 - terms d u c)))

private lemma ct_log_summand (P : PowerSeries (Laurent κ K)) (m n : ℕ) :
    ct (coeff n (log (Laurent κ K)) • coeff m ((-P) ^ n)) =
      -(ct (coeff m (P ^ n)) / (n : K)) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [coeff_log, ite_eq_right hn, neg_pow P, smul_eq_mul]
  have hsign : (-1 : PowerSeries (Laurent κ K)) ^ n =
      C (algebraMap ℚ (Laurent κ K) ((-1 : ℚ) ^ n)) := by simp only [map_pow, map_neg, map_one]
  rw [hsign, coeff_C_mul, ← mul_assoc, ← map_mul]
  have hrat : (-1 : ℚ) ^ (n + 1) / n * (-1) ^ n = -(1 / (n : ℚ)) := by
    rw [div_mul_eq_mul_div, pow_succ, mul_right_comm, ← mul_pow]
    simp [neg_div]
  rw [hrat, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
  change (AddMonoidAlgebra.single 0 _ * _ : Laurent κ K).coeff 0 = _
  rw [AddMonoidAlgebra.coeff_single_zero_mul, map_neg, map_div₀, map_one, map_natCast]
  change -((1 : K) / n) * ct (coeff m (P ^ n)) = _
  ring

private lemma ctLog_as_sum {d : ι → ℕ} {u : ι → κ → ℤ} (c : ι → K) (hd : ∀ i, 0 < d i)
    (m : ℕ) :
    ctLog d u c m = ∑ᶠ n : ℕ, -(ct (coeff m (terms d u c ^ n)) / (n : K)) := by
  have hs : HasSubst (-terms d u c) := by
    apply HasSubst.of_constantCoeff_zero'
    simp [terms, zero_pow (hd _).ne']
  rw [ctLog, logOf_eq, sub_sub_cancel_left, coeff_subst' hs,
    ct.map_finsum (coeff_subst_finite' hs (log _) m)]
  exact finsum_congr fun n => ct_log_summand _ _ n

/-- A unique nonnegative relation of degree `m` leaves just one multinomial term. -/
theorem ctLog_unique {d : ι → ℕ} {u : ι → κ → ℤ} (c : ι → K)
    (hd : ∀ i, 0 < d i) (a : ι → ℕ) (m : ℕ) (_hm : 0 < m)
    (h : ∀ b : ι → ℕ, ((∑ i, b i * d i) = m ∧ (∀ j, ∑ i, (b i : ℤ) * u i j = 0)) ↔
      b = a) :
    ctLog d u c m = -((Nat.multinomial Finset.univ a : K) / (∑ i, a i : ℕ)) *
      ∏ i, c i ^ a i := by
  classical
  rw [ctLog_as_sum c hd m, finsum_eq_single _ (∑ i, a i)]
  · simp only [terms, Finset.sum_pow_eq_sum_piAntidiag, map_sum, ct_prod, h]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true]
      ring
    · intro b _ hba
      simp [hba]
    · simp [Finset.mem_piAntidiag]
  · intro n hn
    simp only [terms, Finset.sum_pow_eq_sum_piAntidiag, map_sum, ct_prod, h]
    rw [Finset.sum_eq_zero, zero_div, neg_zero]
    intro b hb
    have hba : b ≠ a := by
      rintro rfl
      exact hn (Finset.mem_piAntidiag.mp hb).1.symm
    simp [hba]

/-- Without any degree-`m` zero-displacement relation the coefficient vanishes. -/
theorem ctLog_zero_of_no_relation {d : ι → ℕ} {u : ι → κ → ℤ} (c : ι → K)
    (hd : ∀ i, 0 < d i) (m : ℕ)
    (h : ∀ b : ι → ℕ, (∑ i, b i * d i) = m → (∀ j, ∑ i, (b i : ℤ) * u i j = 0) → False) :
    ctLog d u c m = 0 := by
  classical
  rw [ctLog_as_sum c hd m]
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  simp only [terms, Finset.sum_pow_eq_sum_piAntidiag, map_sum, ct_prod]
  rw [Finset.sum_eq_zero, zero_div, neg_zero]
  intro b _
  rw [ite_eq_right (fun hb => h b hb.1 hb.2), mul_zero]

omit [Algebra ℚ K] in
private lemma gauge_prod [Fintype κ] (u : ι → κ → ℤ) (w : κ → K) (hw : ∀ j, w j ≠ 0)
    (b : ι → ℕ) (hu : ∀ j, ∑ i, (b i : ℤ) * u i j = 0) :
    ∏ i, (∏ j, w j ^ u i j) ^ b i = 1 := by
  classical
  simp only [← Finset.prod_pow]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro j _
  have aux (s : Finset ι) :
      ∏ i ∈ s, (w j ^ u i j) ^ b i = w j ^ (∑ i ∈ s, (b i : ℤ) * u i j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ (hw j), zpow_mul',
        zpow_natCast, ih]
  rw [aux, hu j, zpow_zero]

/-- The substitutions `t ↦ s t` and `zⱼ ↦ wⱼ zⱼ` contribute only `s^m` at degree `m`.
All Laurent gauge factors cancel on zero-displacement terms. -/
theorem ctLog_rescale_gauge [Fintype κ] {d : ι → ℕ} (u : ι → κ → ℤ) (c : ι → K)
    (hd : ∀ i, 0 < d i) (s : K) (w : κ → K) (hw : ∀ j, w j ≠ 0) (m : ℕ) :
    ctLog d u (fun i => c i * s ^ d i * ∏ j, w j ^ u i j) m =
      s ^ m * ctLog d u c m := by
  classical
  rw [ctLog_as_sum _ hd, ctLog_as_sum _ hd, mul_finsum]
  apply finsum_congr
  intro n
  rw [mul_neg, ← mul_div_assoc]
  congr 2
  simp only [terms, Finset.sum_pow_eq_sum_piAntidiag, map_sum, ct_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs with hb
  · simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul' s, Finset.prod_pow_eq_pow_sum,
      hb.1, gauge_prod u w hw b hb.2, mul_one]
    ring
  · simp

end Turns.Circuit
