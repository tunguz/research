import Turns.ReversalRepeatExact

/-! # The second scale and specialization to exact lifts -/

namespace Turns.Repeated

open MvPolynomial IsUltrametricDist Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem scale_bound (h₃ : ‖(3 : K)‖ < 1)
    {W : ℕ → Row K} (hi : IntegralRows W) (hw : WeightRows W)
    {ρ : K} (hρ : ρ ≠ 0) (hρ' : ‖ρ‖ ≤ 1)
    {x : Fin 6 → K} (hx : ∀ i, ‖x i‖ ≤ ‖ρ‖ ^ weight i)
    {s Q : K} (hQ : Q ≠ 0)
    (hm : ∀ n : ℕ, 2 ≤ n →
      eval x ((W n).coeff 0) = Q * (Pressure.z (2*n) : K) * s^(2*n)) :
    ‖s^2 / ρ‖ ≤ 1 := by
  by_contra! h
  have hp := norm_pos_iff.mpr hQ
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / ‖Q‖) h
  have hn : 2 ≤ 2 * 3 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  have hk' : k ≤ 2 * 3 ^ k := (Nat.lt_pow_self (by decide : 1 < 3)).le.trans
    (Nat.le_mul_of_pos_left _ (by decide))
  have hl := (div_lt_iff₀ hp).mp (hk.trans_le (pow_le_pow_right₀ h.le hk'))
  have hu := weighted_bound (norm_nonneg _) hρ' hx _ (hi _ 0) (hw (2 * 3 ^ k))
  rw [hm _ hn, show 2 * (2 * 3 ^ k) = 4 * 3 ^ k by ring, norm_mul,
    norm_mul, norm_int_unit h₃ (Pressure.z_unit k), mul_one, norm_pow] at hu
  apply hl.not_ge
  rw [norm_div, norm_pow, div_pow, div_mul_eq_mul_div, mul_comm, ← pow_mul,
    show 2 * (2 * 3 ^ k) = 4 * 3 ^ k by ring, div_le_iff₀
      (pow_pos (norm_pos_iff.mpr hρ) _), one_mul]
  exact hu

variable {σ : Type*} {w : σ → ℕ} {r : ℝ} {x y : σ → K}

private theorem product_perturb {a b c d : K} {u v : ℝ} (ha : ‖a‖ ≤ u) (hd : ‖d‖ ≤ v)
    (hb : ‖b-d‖ < v) (hc : ‖a-c‖ < u) :
    ‖a*b - c*d‖ < u*v := by
  have hu : 0 < u := (norm_nonneg _).trans_lt hc
  have hv : 0 < v := (norm_nonneg _).trans_lt hb
  rw [show a*b - c*d = a*(b-d) + (a-c)*d by ring]
  apply (norm_add_le_max _ _).trans_lt
  rw [norm_mul,norm_mul]
  exact max_lt ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hb hu)) ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hc hv))

private theorem power_perturb {a b : K} {u : ℝ} (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ u)
    (hab : ‖a-b‖ < u) (n : ℕ) : ‖a^n - b^n‖ < u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact product_perturb (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha _)
      hb hab ih

private theorem finite_perturb {a b : σ → K} {u : σ → ℝ} (ha : ∀ i, ‖a i‖ ≤ u i)
    (hb : ∀ i, ‖b i‖ ≤ u i) (hab : ∀ i, ‖a i - b i‖ < u i) (s : Finset σ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ < ∏ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    exact product_perturb (ha i)
      (by rw [norm_prod]; exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hb j)) ih (hab i)

theorem weighted_difference (hr : 0 < r) (hr' : r ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ r ^ w i) (hy : ∀ i, ‖y i‖ ≤ r ^ w i)
    (hxy : ∀ i, ‖x i - y i‖ < r ^ w i)
    {n : ℕ} (f : MvPolynomial σ K) (hf : ∀ d, ‖f.coeff d‖ ≤ 1)
    (hw : ∀ d ∈ f.support, n ≤ Finsupp.weight w d) :
    ‖eval x f - eval y f‖ < r ^ n := by
  rw [eval_eq,eval_eq,← Finset.sum_sub_distrib]
  refine norm_finset_sum_lt (pow_pos hr _) _ ?_
  intro d hd
  rw [← mul_sub,norm_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hf d))
  apply lt_of_lt_of_le _ (pow_le_pow_of_le_one hr.le hr' (hw d hd))
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm (d _), pow_mul]
  apply finite_perturb
  · intro i
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
  · intro i
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _
  · intro i
    exact power_perturb (hx i) (hy i) (hxy i) _

theorem weighted_lift (hr : 0 < r) (hr' : r < 1)
    (hx : ∀ i, ‖x i‖ ≤ r ^ w i) (hy : ∀ i, ‖y i‖ ≤ r ^ w i)
    (hxy : ∀ i, ‖x i - y i‖ < r ^ w i)
    {n : ℕ} (f : MvPolynomial σ K) (hf : ∀ d, ‖f.coeff d‖ ≤ 1)
    (hw : ∀ d ∈ f.support, n ≤ Finsupp.weight w d)
    (hvan : eval y (weightedHomogeneousComponent w n f) = 0) :
    ‖eval x f‖ < r ^ n := by
  let g := f - weightedHomogeneousComponent w n f
  have he (d) : g.coeff d = if Finsupp.weight w d = n then 0 else f.coeff d := by
    dsimp [g]
    rw [coeff_weightedHomogeneousComponent]
    split <;> simp
  have hi (d) : ‖g.coeff d‖ ≤ 1 := by
    rw [he]
    split
    · simp
    · exact hf d
  have hs : ∀ d ∈ g.support, n+1 ≤ Finsupp.weight w d := by
    intro d hd
    rw [mem_support_iff, he] at hd
    split at hd
    · exact False.elim (hd rfl)
    · have := hw d (mem_support_iff.mpr hd)
      omega
  have hb := weighted_bound hr.le hr'.le hy g hi hs
  dsimp [g] at hb
  rw [map_sub,hvan,sub_zero] at hb
  have ht : ‖eval y f‖ < r^n :=
    hb.trans_lt (by rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hr _) hr')
  have hh := weighted_difference hr hr'.le hx hy hxy f hf hw
  have h := (norm_add_le_max _ _).trans_lt (max_lt hh ht)
  rwa [sub_add_cancel] at h

end Turns.Repeated
