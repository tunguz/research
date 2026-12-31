import Turns.ReversalRepeatStrict
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! # Integral weighted polynomials evaluated at a small tuple -/

namespace Turns.Repeated

open MvPolynomial IsUltrametricDist Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {σ : Type*} {w : σ → ℕ} {r : ℝ} {x : σ → K}

theorem norm_finset_sum_le {ι : Type*} {f : ι → K} {b : ℝ} (hb : 0 ≤ b)
    (s : Finset ι) (h : ∀ i ∈ s, ‖f i‖ ≤ b) : ‖∑ i ∈ s, f i‖ ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans
      (max_le (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj))))

omit [IsUltrametricDist K] in
theorem monomial_le (_hr : 0 ≤ r) (hx : ∀ i, ‖x i‖ ≤ r ^ w i)
    {a : K} (ha : ‖a‖ ≤ 1) (d : σ →₀ ℕ) :
    ‖a * ∏ i ∈ d.support, x i ^ d i‖ ≤ r ^ Finsupp.weight w d := by
  rw [norm_mul, norm_prod]
  apply le_trans (mul_le_of_le_one_left (Finset.prod_nonneg (fun i _ => norm_nonneg _)) ha)
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  rw [norm_pow, smul_eq_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

/-- Only the weighted support lower bound is needed. No bound on the
number of monomials or on their ordinary degrees is used. -/
theorem weighted_bound (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : ∀ i, ‖x i‖ ≤ r ^ w i)
    {n : ℕ} (f : MvPolynomial σ K) (hf : ∀ d, ‖f.coeff d‖ ≤ 1)
    (hw : ∀ d ∈ f.support, n ≤ Finsupp.weight w d) :
    ‖eval x f‖ ≤ r ^ n := by
  rw [eval_eq]
  exact norm_finset_sum_le (pow_nonneg hr n) _ fun d hd =>
    (monomial_le hr hx (hf d) d).trans (pow_le_pow_of_le_one hr hr' (hw d hd))

theorem integral_eval (hx : ∀ i, ‖x i‖ ≤ 1)
    (f : MvPolynomial σ K) (hf : ∀ d, ‖f.coeff d‖ ≤ 1) : ‖eval x f‖ ≤ 1 := by
  apply weighted_bound (w := fun _ => 1) (r := 1) (n := 0) (by norm_num) le_rfl
    (fun i => by simpa using hx i) f hf (fun _ _ => Nat.zero_le _)

theorem eval_sub_constant (hw : ∀ i, 0 < w i)
    (hr : 0 ≤ r) (hr' : r < 1) (hx : ∀ i, ‖x i‖ ≤ r ^ w i)
    (f : MvPolynomial σ K) (hf : ∀ d, ‖f.coeff d‖ ≤ 1) :
    ‖eval x f - constantCoeff f‖ < 1 := by
  classical
  let term (d : σ →₀ ℕ) := f.coeff d * ∏ i ∈ d.support, x i ^ d i
  have hterm (d : σ →₀ ℕ) (h : d ≠ 0) : ‖term d‖ < 1 := by
    have hp : 0 < Finsupp.weight w d := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact sum_pos (fun i hi => Nat.mul_pos (Nat.pos_of_ne_zero
        (Finsupp.mem_support_iff.mp hi)) (hw i)) (Finsupp.support_nonempty_iff.mpr h)
    exact (monomial_le hr hx (hf d) d).trans_lt (pow_lt_one₀ hr hr' hp.ne')
  rw [eval_eq, constantCoeff_eq]
  change ‖∑ d ∈ f.support, term d - f.coeff 0‖ < 1
  by_cases h : (0 : σ →₀ ℕ) ∈ f.support
  · have he : term 0 = f.coeff 0 := by simp [term]
    rw [← he, ← sum_erase_eq_sub h]
    exact norm_finset_sum_lt zero_lt_one _ (fun d hd => hterm d (mem_erase.mp hd).1)
  · rw [notMem_support_iff.mp h, sub_zero]
    exact norm_finset_sum_lt zero_lt_one _ (fun d hd =>
      hterm d (fun he => h (he ▸ hd)))

omit [IsUltrametricDist K] in
theorem decompose (f : Polynomial (MvPolynomial σ K)) (x : σ → K) (J : K) :
    f.eval₂ (eval x) J = f.divX.eval₂ (eval x) J * J + eval x (f.coeff 0) := by
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] using congrArg (Polynomial.eval₂ (eval x) J) f.divX_mul_X_add.symm

/-- All coefficients of the polynomial in J are integral at integral inputs. -/
theorem integral_eval₂ {J : K} (hJ : ‖J‖ ≤ 1) (hx : ∀ i, ‖x i‖ ≤ 1)
    (f : Polynomial (MvPolynomial σ K)) (hf : ∀ k d, ‖(f.coeff k).coeff d‖ ≤ 1) :
    ‖f.eval₂ (eval x) J‖ ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine norm_finset_sum_le zero_le_one _ ?_
  intro k _
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJ)).trans
    (integral_eval hx _ (hf k))

/-- The quotient is taken in the polynomial ring before evaluation.
Its residue is exactly the first variation at the origin. -/
theorem quotient_small (hw : ∀ i, 0 < w i)
    (hr : 0 ≤ r) (hr' : r < 1) (hx : ∀ i, ‖x i‖ ≤ r ^ w i)
    {J : K} (hJ : ‖J‖ < 1) (f : Polynomial (MvPolynomial σ K))
    (hf : ∀ k d, ‖(f.coeff k).coeff d‖ ≤ 1) :
    ‖f.divX.eval₂ (eval x) J - constantCoeff (f.coeff 1)‖ < 1 := by
  rw [decompose f.divX, Polynomial.coeff_divX, zero_add, add_sub_assoc]
  have hi : ∀ i, ‖x i‖ ≤ 1 := fun i => (hx i).trans (pow_le_one₀ hr hr'.le)
  have ha := integral_eval₂ hJ.le hi f.divX.divX
    (by intro k d; rw [Polynomial.coeff_divX, Polynomial.coeff_divX]; apply hf)
  refine (norm_add_le_max _ _).trans_lt (max_lt ?_ (eval_sub_constant hw hr hr' hx _ (hf 1)))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hJ

theorem difference_norm (hw : ∀ i, 0 < w i)
    (hr : 0 ≤ r) (hr' : r < 1) (hx : ∀ i, ‖x i‖ ≤ r ^ w i)
    {J : K} (hJ : ‖J‖ < 1) (f : Polynomial (MvPolynomial σ K))
    (hf : ∀ k d, ‖(f.coeff k).coeff d‖ ≤ 1)
    (hunit : ‖constantCoeff (f.coeff 1)‖ = 1) :
    ‖f.eval₂ (eval x) J - eval x (f.coeff 0)‖ = ‖J‖ := by
  have hq := quotient_small hw hr hr' hx hJ f hf
  rw [← hunit] at hq
  have h := norm_add_eq_max_of_norm_ne_norm hq.ne
  rw [sub_add_cancel, max_eq_right hq.le, hunit] at h
  rw [decompose f, add_sub_cancel_right, norm_mul, h, one_mul]

end Turns.Repeated
