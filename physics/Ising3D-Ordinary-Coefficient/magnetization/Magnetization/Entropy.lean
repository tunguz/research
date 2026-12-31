import Ising.Shared.Foundations.Prelude

/-!
# Entropy and the exponent in coefficient inversion

Section 4 of *Spontaneous magnetization in the cubic Ising model from a
single ordinary coefficient*. The dual estimate is first proved for all
real frequencies, so both its sharpness and the lower bound on the entropy
follow without differentiating at an endpoint.
-/

namespace Magnetization

/-- The binomial rate function. At `t = 1` the second term is zero. -/
noncomputable def entropy (t : ℝ) : ℝ :=
  (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)

private lemma weighted_log_sub {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    c * (Real.log a - Real.log c) ≤ a - c := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    simpa using ha.le
  rw [← Real.log_div ha.ne' hp.ne']
  calc
    _ ≤ c * (a / c - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ha hp)) hp.le
    _ = a - c := by rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]

/-- The dual inequality, including the endpoint where a weight vanishes. -/
theorem entropy_dual {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (G : ℝ) :
    t * G - entropy t ≤ 2 * Real.log (Real.cosh (G / 2)) := by
  have hc := Real.cosh_pos (G / 2)
  have hp := weighted_log_sub (div_pos (Real.exp_pos (G / 2)) hc)
    (add_nonneg zero_le_one ht.1)
  have hm := weighted_log_sub (div_pos (Real.exp_pos (-(G / 2))) hc)
    (sub_nonneg.mpr ht.2)
  rw [Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp] at hp hm
  have hsum : Real.exp (G / 2) / Real.cosh (G / 2) +
      Real.exp (-(G / 2)) / Real.cosh (G / 2) = 2 := by
    rw [← add_div, div_eq_iff hc.ne', Real.cosh_eq]
    ring
  unfold entropy
  linarith only [hp, hm, hsum]

/-- Testing the dual inequality at `G = 2t` gives the quadratic bound. -/
theorem sq_le_entropy {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t ^ 2 ≤ entropy t := by
  have h := entropy_dual ht (2 * t)
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  have hlog := (Real.log_le_iff_le_exp (Real.cosh_pos t)).2 (Real.cosh_le_exp_half_sq t)
  linarith only [h, hlog]

/-- Exact equality at the saddle point. -/
theorem entropy_dual_tanh (G : ℝ) :
    Real.tanh (G / 2) * G - entropy (Real.tanh (G / 2)) =
      2 * Real.log (Real.cosh (G / 2)) := by
  have hc := (Real.cosh_pos (G / 2)).ne'
  have hp : 1 + Real.tanh (G / 2) = Real.exp (G / 2) / Real.cosh (G / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh, add_div, div_self hc]
  have hm : 1 - Real.tanh (G / 2) = Real.exp (-(G / 2)) / Real.cosh (G / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div, div_self hc]
  unfold entropy
  rw [congrArg Real.log hp, congrArg Real.log hm,
    Real.log_div (Real.exp_pos _).ne' hc, Real.log_div (Real.exp_pos _).ne' hc,
    Real.log_exp, Real.log_exp]
  ring

/-- The maximum in the manuscript's dual formula. -/
theorem entropy_dual_max {G : ℝ} (hG : 0 ≤ G) :
    IsGreatest ((fun t ↦ t * G - entropy t) '' Set.Icc (0 : ℝ) 1)
      (2 * Real.log (Real.cosh (G / 2))) := by
  refine ⟨⟨Real.tanh (G / 2), ⟨?_, (Real.tanh_lt_one _).le⟩, entropy_dual_tanh G⟩, ?_⟩
  · rw [Real.tanh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).le
  · rintro _ ⟨t, ht, rfl⟩
    exact entropy_dual ht G

/-- In the strip parametrization the dual value is exactly `log D`. -/
theorem entropy_dual_value {D : ℝ} (hD : 1 ≤ D) :
    2 * Real.log (Real.cosh (2 * Real.arcosh (Real.sqrt D) / 2)) = Real.log D := by
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    Real.cosh_arcosh (Real.one_le_sqrt.mpr hD), Real.log_sqrt (zero_le_one.trans hD)]
  ring

/-- The two positive margins left after the complex growth estimate is inserted
into the inversion integral. No hypotheses on the coefficient array are needed. -/
theorem entropy_reserve {n a D : ℝ} (hn : 0 < n) (ha : a ∈ Set.Icc (0 : ℝ) n)
    (hD : 1 ≤ D) :
    -n * Real.log D + 0.995 * a * (2 * Real.arcosh (Real.sqrt D)) -
      0.999 * n * entropy (a / n) ≤
      -0.005 * n * Real.log D - 0.004 * n * entropy (a / n) := by
  have ht : a / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 hn.le, (div_le_one hn).mpr ha.2⟩
  have h := entropy_dual ht (2 * Real.arcosh (Real.sqrt D))
  rw [entropy_dual_value hD] at h
  have h' := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hn.ne'] at h'
  linarith only [h']

/-- The reverse triangle inequality on the open temperature disk. -/
theorem one_le_disk_ratio {Y : ℂ} (hY : ‖Y‖ < 1) :
    1 ≤ ‖1 - Y‖ / (1 - ‖Y‖) := by
  apply (one_le_div (sub_pos.mpr hY)).2
  simpa using norm_sub_norm_le (1 : ℂ) Y

/-- Equation (dual) at complex temperature. -/
theorem entropy_dual_disk {Y : ℂ} (hY : ‖Y‖ < 1) :
    let D := ‖1 - Y‖ / (1 - ‖Y‖)
    let G := 2 * Real.arcosh (Real.sqrt D)
    IsGreatest ((fun t ↦ t * G - entropy t) '' Set.Icc (0 : ℝ) 1) (Real.log D) := by
  have hD := one_le_disk_ratio hY
  have h := entropy_dual_max (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (Real.arcosh_nonneg (Real.one_le_sqrt.mpr hD)))
  rw [entropy_dual_value hD] at h
  exact h

/-- Equation (reserve) on the whole open temperature disk. -/
theorem entropy_reserve_disk {n a : ℝ} (hn : 0 < n) (ha : a ∈ Set.Icc (0 : ℝ) n)
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    let D := ‖1 - Y‖ / (1 - ‖Y‖)
    let G := 2 * Real.arcosh (Real.sqrt D)
    (-n) * Real.log D + 0.995 * a * G - 0.999 * n * entropy (a / n) ≤
      -0.005 * n * Real.log D - 0.004 * n * entropy (a / n) :=
  entropy_reserve hn ha (one_le_disk_ratio hY)

/-! ## Binomial weights in the magnetic frequency decomposition -/

private lemma exp_entropy_nat {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    Real.exp (n * entropy (j / (n : ℝ))) =
      (1 + j / (n : ℝ)) ^ (n + j) * (1 - j / (n : ℝ)) ^ (n - j) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : n * (1 + j / (n : ℝ)) = ((n + j : ℕ) : ℝ) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ hn'.ne', Nat.cast_add]
  have hm : n * (1 - j / (n : ℝ)) = ((n - j : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hn'.ne', Nat.cast_sub hj]
  unfold entropy
  rw [mul_add, ← mul_assoc, hp, ← mul_assoc, hm, Real.exp_add,
    Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (by positivity)]
  rcases hj.eq_or_lt with rfl | h
  · simp
  · have hj' : (j : ℝ) < n := by exact_mod_cast h
    rw [Real.exp_log (sub_pos.mpr ((div_lt_one hn').mpr hj'))]

/-- Retaining only the term of order `n + j` in the tilted binomial expansion
gives the exponential bound in the proof of the frequency block lemma. -/
theorem choose_le_exp_entropy {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ((2 * n).choose (n + j) : ℝ) ≤ 4 ^ n * Real.exp (-n * entropy (j / (n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hm : 0 ≤ 1 - j / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn').mpr hj')
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    mul_comm, exp_entropy_nat hn hj]
  let f (k : ℕ) := (1 + j / (n : ℝ)) ^ k * (1 - j / (n : ℝ)) ^ (2 * n - k) *
    ((2 * n).choose k : ℝ)
  have hsum : (∑ k ∈ Finset.range (2 * n + 1), f k) = (4 : ℝ) ^ n := by
    unfold f
    rw [← add_pow, show 1 + j / (n : ℝ) + (1 - j / (n : ℝ)) = 2 by ring, pow_mul]
    norm_num
  rw [← hsum]
  have hle := Finset.single_le_sum (f := f) (fun k _ => by unfold f; positivity)
    (Finset.mem_range.mpr (by omega : n + j < 2 * n + 1))
  simpa only [f, show 2 * n - (n + j) = n - j by omega] using hle

/-- The normalized activity coefficient bound for every frequency, including
the last one. The coefficient at `j = n` uses `0 ^ 0 = 1` in the binomial sum. -/
theorem frequency_weight_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ((2 * n).choose (n + j) : ℝ) / (2 * n).choose n ≤
      (2 * n + 1) * Real.exp (-n * entropy (j / (n : ℝ))) := by
  have hpos : 0 < (Nat.centralBinom n : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have hcentral : (4 : ℝ) ^ n ≤ (2 * n + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  refine (div_le_iff₀ hpos).2 ((choose_le_exp_entropy hn hj).trans ?_)
  rw [mul_right_comm (2 * (n : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right hcentral (Real.exp_pos _).le

/-- A supporting line to the rate function at any interior point. -/
theorem entropy_support {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    entropy y - entropy x ≤ (y - x) * Real.log ((1 + y) / (1 - y)) := by
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hy.1
  have hm := sub_pos.mpr hy.2
  rw [Real.log_div hp.ne' hm.ne']
  unfold entropy
  linarith only [weighted_log_sub hp (add_nonneg zero_le_one hx.1),
    weighted_log_sub hm (sub_nonneg.mpr hx.2)]

theorem entropy_mono : MonotoneOn entropy (Set.Icc (0 : ℝ) 1) := by
  intro y hy x hx h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hy' := hlt.trans_le hx.2
  have hlog : 0 ≤ Real.log ((1 + y) / (1 - y)) :=
    Real.log_nonneg ((one_le_div (sub_pos.mpr hy')).2 (by linarith [hy.1]))
  exact sub_nonpos.mp ((entropy_support hx ⟨hy.1, hy'⟩).trans
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hlog))

private lemma exp_entropy_step {n j : ℝ} (hj : 0 ≤ j) (h : j + 1 < n) :
    (n - (j + 1)) * Real.exp (n * entropy ((j + 1) / n)) ≤
      (n + (j + 1)) * Real.exp (n * entropy (j / n)) := by
  have hn : 0 < n := by linarith
  have hx : j / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hj hn.le, (div_le_one hn).mpr (by linarith)⟩
  have hy : (j + 1) / n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one hn).mpr h⟩
  have hs := mul_le_mul_of_nonneg_left (entropy_support hx hy) hn.le
  have he : n * ((j + 1) / n - j / n) = 1 := by field_simp; ring
  have hr : (1 + (j + 1) / n) / (1 - (j + 1) / n) =
      (n + (j + 1)) / (n - (j + 1)) := by field_simp
  rw [← mul_assoc, he, one_mul, hr, mul_sub] at hs
  have ha := Real.exp_le_exp.mpr hs
  rw [Real.exp_sub, Real.exp_log (div_pos (by positivity) (sub_pos.mpr h)),
    div_le_div_iff₀ (Real.exp_pos _) (sub_pos.mpr h), mul_comm] at ha
  exact ha

/-- A direct binomial ratio argument avoids using Stirling asymptotics
for the central frequencies. The extra factor `n - j` telescopes. -/
theorem entropy_tilted_choose_le {n j : ℕ} (hj : j < n) :
    ((2 * n).choose (n + j) : ℝ) * ((n : ℝ) - j) * Real.exp (n * entropy (j / (n : ℝ))) ≤
      (Nat.centralBinom n : ℝ) * n := by
  induction j with
  | zero => simp [entropy, Nat.centralBinom_eq_two_mul_choose]
  | succ j ih =>
    have h : (j : ℝ) + 1 < n := by exact_mod_cast hj
    have hr : ((2 * n).choose (n + (j + 1)) : ℝ) * (n + ((j : ℝ) + 1)) =
        ((2 * n).choose (n + j) : ℝ) * ((n : ℝ) - j) := by
      have he := Nat.choose_succ_right_eq (2 * n) (n + j)
      rw [show 2 * n - (n + j) = n - j by omega, Nat.add_assoc] at he
      rw [← Nat.cast_sub (by omega : j ≤ n)]
      exact_mod_cast he
    rw [Nat.cast_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (exp_entropy_step (Nat.cast_nonneg j) h)
      (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc, hr]
    exact ih (by omega)

/-- A constant-prefactor estimate on the inner half of the frequency range. -/
theorem frequency_weight_half_le {n j : ℕ} (hn : 0 < n) (hj : 2 * j ≤ n) :
    ((2 * n).choose (n + j) : ℝ) / (2 * n).choose n ≤
      2 * Real.exp (-n * entropy (j / (n : ℝ))) := by
  have hp : 0 < (Nat.centralBinom n : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj' : 2 * (j : ℝ) ≤ n := by exact_mod_cast hj
  have h := entropy_tilted_choose_le (by omega : j < n)
  rw [Nat.centralBinom_eq_two_mul_choose] at hp h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hp (Real.exp_pos _)]
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ ((2 * n).choose (n + j) : ℝ) * Real.exp (n * entropy (j / (n : ℝ))) *
        (2 * ((n : ℝ) - j)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith only [h]

/-- Across both frequency regimes we may trade a small part of the
exponent for a constant uniform in the row, column and block scale. -/
theorem frequency_weight_block_le {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) j) :
    ((2 * n).choose (n + j) : ℝ) / (2 * n).choose n ≤
      8000 * Real.exp (-0.999 * n * entropy (a / n)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have ht : j / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').2 hj'⟩
  have hs : a / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 hn'.le, (div_le_one hn').2 (ha.2.trans hj')⟩
  have hm := entropy_mono hs ht (div_le_div_of_nonneg_right ha.2 hn'.le)
  refine le_trans (b := 8000 * Real.exp (-0.999 * n * entropy (j / (n : ℝ)))) ?_
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hm (mul_nonpos_of_nonpos_of_nonneg
        (by norm_num) hn'.le))) (by norm_num))
  by_cases h : 2 * j ≤ n
  · refine (frequency_weight_half_le hn h).trans ?_
    have hi := (sq_nonneg _).trans (sq_le_entropy ht)
    exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith) hi)) (Real.exp_pos _).le (by norm_num)
  · refine (frequency_weight_le hn hj).trans ?_
    have hj2 : (n : ℝ) < 2 * j := by exact_mod_cast lt_of_not_ge h
    have hhalf : 1 / 2 ≤ j / (n : ℝ) := (le_div_iff₀ hn').2 (by linarith)
    have hi : 1 / 4 ≤ entropy (j / (n : ℝ)) := by nlinarith [sq_le_entropy ht]
    have hc : 2 * (n : ℝ) + 1 ≤ 8000 * Real.exp (0.001 * n * entropy (j / (n : ℝ))) := by
      linarith only [Real.add_one_le_exp (0.001 * n * entropy (j / (n : ℝ))),
        mul_le_mul_of_nonneg_left hi hn'.le]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

end Magnetization
