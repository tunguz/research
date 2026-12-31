import Magnetization.SeparationRanks

/-!
# The two separating arrays (Proposition 2.3)

All multiples of eight from 128 onwards are perturbed. The arrays are real
functions for the purpose of taking limits. The theorem also exhibits them
as the coefficients of genuine integral polynomials of degree exactly `2n`.
-/

open Filter Finset Polynomial
noncomputable section
namespace Magnetization.Separation

def shifted (n k : ℕ) : ℝ :=
  if 128 ≤ n ∧ n % 8 = 0 then base n k + perturb (n/4) k else base n k

def normalized (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  a n k / (central n * multiplicity n k)

def IntegralRow (n : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ P : ℤ[X], P.natDegree = 2*n ∧ (∀ k, a k = (P.coeff k : ℝ)) ∧
    ∀ k ≤ 2*n, 0 < P.coeff k

def RankRow (n : ℕ) (a : ℕ → ℝ) : Prop :=
  Pairs.wang n 0 a = 0 ∧ Pairs.wang n (6*n) a = 1 ∧
    ∀ j < 6*n, Pairs.wang n j a ≤ Pairs.wang n (j+1) a

private theorem shifted_cases (n : ℕ) :
    shifted n = base n ∨
      ∃ m : ℕ, 32 ≤ m ∧ n = 4*m ∧ shifted n = fun k ↦ base (4*m) k + perturb m k := by
  by_cases h : 128 ≤ n ∧ n % 8 = 0
  · right
    have he : n = 4*(n/4) := by omega
    refine ⟨n/4, by omega, he, ?_⟩
    funext k
    rw [shifted, ite_eq_left h, ← he]
  · left
    funext k
    rw [shifted, ite_eq_right h]

private theorem integral_of_bounds (n : ℕ) (a : ℕ → ℝ)
    (hi : ∀ k, ∃ b : ℤ, a k = (b:ℝ)) (hp : ∀ k ≤ 2*n, 0 < a k)
    (hz : ∀ k > 2*n, a k = 0) : IntegralRow n a := by
  choose b hb using hi
  let P : ℤ[X] := ∑ k ∈ range (2*n+1), C (b k) * X^k
  have he (k : ℕ) : a k = (P.coeff k : ℝ) := by
    by_cases h : k ≤ 2*n
    · simp [P, mem_range, Nat.lt_succ_of_le h, hb]
    · simp [P, mem_range, h, hz k (by omega)]
  have hv (k : ℕ) (hk : k ≤ 2*n) : 0 < P.coeff k := by
    have ht := hp k hk
    rw [he] at ht
    exact_mod_cast ht
  refine ⟨P, natDegree_eq_of_le_of_coeff_ne_zero ?_ (hv _ le_rfl).ne', he, hv⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hs := hz k hk
  rw [he] at hs
  exact_mod_cast hs

private theorem base_int (n k : ℕ) : ∃ b : ℤ, base n k = (b:ℝ) := by
  refine ⟨((n+k-1).choose k : ℤ) * (⌊central n * profile n k⌋₊ : ℤ), ?_⟩
  simp [base, multiplicity, v]

private theorem perturb_int (m k : ℕ) : ∃ b : ℤ, perturb m k = (b:ℝ) := by
  unfold perturb
  split_ifs
  · refine ⟨(⌊central (4*m)/(10*ratio m m)⌋₊ : ℤ) * (-1)^(k-m) *
      ((4*m).choose (k-m) : ℤ), ?_⟩
    simp [amplitude]
  · exact ⟨0, by simp⟩

theorem base_row {n : ℕ} (hn : 0 < n) :
    IntegralRow n (base n) ∧ RankRow n (base n) := by
  have he := endpoints hn (base n) (by simp [base, multiplicity, v_first hn])
  refine ⟨integral_of_bounds n _ (base_int n) ?_ ?_, he.1, he.2,
    increasing (trend_base_pos hn)⟩
  · exact fun k hk ↦ mul_pos (multiplicity_pos hn _) (v_pos hn hk)
  · exact fun k hk ↦ by simp [base, v_zero hn hk]

theorem shifted_row {n : ℕ} (hn : 0 < n) :
    IntegralRow n (shifted n) ∧ RankRow n (shifted n) := by
  rcases shifted_cases n with h | ⟨m, hm, rfl, h⟩
  · rw [h]; exact base_row hn
  rw [h]
  have he := endpoints hn (fun k ↦ base (4*m) k + perturb m k)
    (by simp [base, multiplicity, v_first hn, perturb, show ¬m ≤ 0 by omega])
  refine ⟨integral_of_bounds _ _ ?_ (fun _ hk ↦ shifted_positive hm hk) ?_,
    he.1, he.2, increasing (trend_shifted_pos hm)⟩
  · intro k
    obtain ⟨p, hp⟩ := base_int (4*m) k
    obtain ⟨q, hq⟩ := perturb_int m k
    exact ⟨p+q, by simp [hp,hq]⟩
  · intro k hk
    simp [base, v_zero hn hk, perturb_zero (show 5*m < k by omega)]

theorem exponential (n j : ℕ) (hj : j ≤ 6*n) :
    |Pairs.wang n j (shifted n) - Pairs.wang n j (base n)| ≤ (1/2:ℝ)^(n/16) / 10 := by
  rcases shifted_cases n with h | ⟨m, hm, rfl, h⟩
  · rw [h, sub_self, abs_zero]; positivity
  · rw [h, show 4*m/16 = m/4 by omega]
    exact wang_change (by omega) hj

def RankLimit (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ j ≤ 6*n,
    |Pairs.wang n j (a n) - F ((1 - j/(6*(n:ℝ)))^2)| < ε

theorem base_limit : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    |normalized base n k - F (node n k)| ≤ ε := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually (ge_mem_nhds hε)] with n hn he k
  exact (base_approx hn k).trans he

theorem base_rank_limit : RankLimit base :=
  Pairs.wang_limit base F F_continuous.continuousOn (fun x hx ↦ F_hot x hx.1) base_limit

theorem shifted_rank_limit : RankLimit shifted := by
  have h : Tendsto (fun n : ℕ ↦ n/16) atTop atTop := by
    apply tendsto_atTop.mpr
    intro i
    filter_upwards [eventually_ge_atTop (16*i)] with n hn
    omega
  have h' := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp h
  intro ε hε
  filter_upwards [base_rank_limit (ε/2) (by positivity),
    h'.eventually (gt_mem_nhds (show (0:ℝ) < ε by assumption))] with n hb he j hj
  change (1/2:ℝ)^(n/16) < ε at he
  exact (abs_sub_le _ (Pairs.wang n j (base n)) _).trans_lt
    (by linarith only [hε, hb j hj, exponential n j hj, he])

theorem peak_limit :
    Tendsto (fun i : ℕ ↦ normalized shifted (8*i) (4*i) - normalized base (8*i) (4*i))
      atTop (nhds (1/10:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop 16,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with i hi he
  rw [Real.dist_eq, normalized, normalized, shifted,
    ite_eq_left (by omega), add_div, add_sub_cancel_left, show 8*i/4 = 2*i by omega,
    show 8*i = 4*(2*i) by omega, show 4*i = 2*(2*i) by omega]
  refine (peak_error (show 0 < 2*i by omega) (even_two_mul i)).trans_lt ?_
  refine lt_of_le_of_lt ?_ he
  apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < i by omega))
  exact_mod_cast (show i ≤ 4*(2*i) by omega)

private theorem column_eight (i : ℕ) : column (8*i) (1/3) = 4*i := by
  rw [column, show (↑(8*i:ℕ):ℝ)*(1/3)/(1-1/3) = (↑(4*i:ℕ):ℝ) by push_cast; ring,
    Nat.floor_natCast]

theorem base_at_third :
    Tendsto (fun n : ℕ ↦ normalized base n (column n (1/3))) atTop (nhds (F (1/3))) := by
  have hr : Tendsto (fun n : ℕ ↦ node n (column n (1/3))) atTop (nhds (1/3:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with n hn he
    have h := rounding hn (show (1/3:ℝ) ∈ Set.Ico 0 1 by constructor <;> norm_num)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg h.1]
    exact h.2.trans he
  have he : Tendsto (fun n : ℕ ↦ normalized base n (column n (1/3)) -
      F (node n (column n (1/3)))) atTop (nhds (0:ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [base_limit (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact (hn _).trans_lt (by linarith)
  simpa [Function.comp_def] using he.add (F_continuous.continuousAt.tendsto.comp hr)

theorem shifted_not_convergent :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ normalized shifted n (column n (1/3))) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have h := hL.sub base_at_third
  have ha : Tendsto (fun i : ℕ ↦ 8*i) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ by simp only [id_eq]; omega) tendsto_id
  have hb : Tendsto (fun i : ℕ ↦ 8*i+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ by simp only [id_eq]; omega) tendsto_id
  have h₁ : L - F (1/3) = 1/10 := by
    apply tendsto_nhds_unique _ peak_limit
    simpa only [Function.comp_def, column_eight] using h.comp ha
  have h₂ : L - F (1/3) = 0 := by
    have hx (i : ℕ) : shifted (8*i+1) = base (8*i+1) := by
      funext k
      rw [shifted, ite_eq_right (by omega)]
    have ht : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (nhds (L - F (1/3))) := by
      simpa only [Function.comp_def, normalized, hx, sub_self] using h.comp hb
    exact tendsto_nhds_unique ht tendsto_const_nhds
  linarith

/-- Proposition 2.3 for the explicit rows `base` and `shifted`. The common
rank limit is the continuous function `p ↦ F ((1-p)²)`. -/
theorem separation :
    (∀ n : ℕ, 0 < n →
      IntegralRow n (base n) ∧ IntegralRow n (shifted n) ∧
      RankRow n (base n) ∧ RankRow n (shifted n)) ∧
    Continuous (fun p : ℝ ↦ F ((1-p)^2)) ∧ RankLimit base ∧ RankLimit shifted ∧
    (∀ n j : ℕ, j ≤ 6*n →
      |Pairs.wang n j (shifted n) - Pairs.wang n j (base n)| ≤ (1/2:ℝ)^(n/16) / 10) ∧
    Tendsto (fun i : ℕ ↦ normalized shifted (8*i) (4*i) - normalized base (8*i) (4*i))
      atTop (nhds (1/10:ℝ)) ∧
    (∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |normalized base n k - F (node n k)| ≤ ε) ∧
    (¬ ∃ L : ℝ, Tendsto (fun n : ℕ ↦ normalized shifted n (column n (1/3))) atTop (nhds L)) := by
  refine ⟨fun n hn ↦ ⟨(base_row hn).1, (shifted_row hn).1,
      (base_row hn).2, (shifted_row hn).2⟩, ?_, base_rank_limit, shifted_rank_limit,
    exponential, peak_limit, base_limit, shifted_not_convergent⟩
  exact F_continuous.comp (by fun_prop : Continuous (fun p : ℝ ↦ (1-p)^2))

open scoped unitInterval

def evaluated (a : ℕ → ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (1-y)^n / central n * ∑ k ∈ range (2*n+1), a n k * y^k

private theorem evaluated_eq (a : ℕ → ℕ → ℝ) (n : ℕ) (p : I) :
    evaluated a n ((1-(p:ℝ))^2) =
      ∑ j : Fin (6*n+1), bernstein (6*n) j p * Pairs.wang n j (a n) := by
  rw [evaluated, central, Pairs.bernstein, Finset.sum_range]
  simp only [bernstein_apply]

/-- The observation following Proposition 2.3. The common rank limit forces
uniform convergence of the evaluated rows, even for the array whose
ordinary entries oscillate at the temperature `1/3`. -/
theorem RankLimit.evaluated_limit {a : ℕ → ℕ → ℝ} (h : RankLimit a) :
    TendstoUniformlyOn (evaluated a) F atTop (Set.Icc (0:ℝ) 1) := by
  let f : C(I, ℝ) := ⟨fun p ↦ F ((1-(p:ℝ))^2), F_continuous.comp (by fun_prop)⟩
  have ht : Tendsto (fun n : ℕ ↦ 6*n) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ by simp only [id_eq]; omega) tendsto_id
  have hu := (bernsteinApproximation_uniform f).comp ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),
    (Metric.tendsto_nhds.mp hu) (ε/2) (by positivity)] with n hn he y hy
  have hsy : Real.sqrt y ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hy.2
  let p : I := ⟨1-Real.sqrt y, ⟨by linarith, by linarith [Real.sqrt_nonneg y]⟩⟩
  have hpy : (1-(p:ℝ))^2 = y := by simp [p, Real.sq_sqrt hy.1]
  let b := bernsteinApproximation (6*n) f
  have hf : f p = F y := congrArg F hpy
  have he' : dist (F y) (b p) < ε/2 := by
    rw [← hf, dist_comm, dist_eq_norm]
    rw [dist_eq_norm] at he
    exact (ContinuousMap.norm_coe_le_norm (b - f) p).trans_lt he
  refine (dist_triangle _ (b p) _).trans_lt ?_
  rw [dist_comm (b p), Real.dist_eq]
  have hd : |evaluated a n y - b p| ≤ ε/2 := by
    rw [← hpy, evaluated_eq, show b = bernsteinApproximation (6*n) f from rfl,
      bernsteinApproximation.apply, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin (6*n+1), bernstein (6*n) j p * (ε/2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg bernstein_nonneg]
        apply mul_le_mul_of_nonneg_left _ bernstein_nonneg
        simpa only [f, ContinuousMap.coe_mk, bernstein.z, Nat.cast_mul, Nat.cast_ofNat]
          using (hn j j.is_le).le
      _ = ε/2 := by rw [← sum_mul, bernstein.probability, one_mul]
  rw [Real.dist_eq] at he'
  rw [Real.dist_eq]
  linarith

theorem both_evaluated_limits :
    TendstoUniformlyOn (evaluated base) F atTop (Set.Icc (0:ℝ) 1) ∧
    TendstoUniformlyOn (evaluated shifted) F atTop (Set.Icc (0:ℝ) 1) :=
  ⟨base_rank_limit.evaluated_limit, shifted_rank_limit.evaluated_limit⟩

end Magnetization.Separation
