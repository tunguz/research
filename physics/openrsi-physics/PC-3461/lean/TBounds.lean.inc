namespace FP
section
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

/-- The centered integral defining T, with continuous endpoint values. -/
structure TData (Q f T : ℝ → ℝ) : Prop where
  cq : ContinuousOn Q I
  cf : ContinuousOn f I
  ct : ContinuousOn T I
  eqn : ∀ x ∈ J, Q x ^ 4 * T x = ∫ y in (-1 : ℝ)..x, Q y ^ 3 * f y
  zero : (∫ y in (-1 : ℝ)..1, Q y ^ 3 * f y) = 0
  qb : ∀ x ∈ I, 1/3 * (1-x^2) ≤ Q x ∧ Q x ≤ 0.36 * (1-x^2)
  fb : ∀ x ∈ I, |f x| ≤ 0.0084

private theorem t_extend {F : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn F I)
    (hb : ∀ x ∈ J, |F x| ≤ c) (x : ℝ) (hx : x ∈ I) : |F x| ≤ c := by
  have he : closure J = I := closure_Ioo (by norm_num)
  exact le_on_closure (f := fun y => |F y|) (g := fun _ => c) hb
    (by rw [he]; exact hc.abs) continuousOn_const (he.symm ▸ hx)

/-- Choose the closer endpoint a. On the interval of length r between a
and x the weight 1-y² is at most 2r, and at x it is at least r. -/
private theorem t_segment {x : ℝ} (hx : x ∈ J) :
    ∃ a r : ℝ, (a = -1 ∨ a = 1) ∧ 0 < r ∧ |x - a| = r ∧ r ≤ 1-x^2 ∧
      ∀ y ∈ uIcc a x, y ∈ I ∧ 1-y^2 ≤ 2*r := by
  rcases le_total x 0 with h|h
  · refine ⟨-1, 1+x, Or.inl rfl, by linarith [hx.1], ?_, ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hx.1)]
      ring
    · nlinarith [hx.1]
    · rw [uIcc_of_le hx.1.le]
      intro y hy
      exact ⟨⟨hy.1, hy.2.trans hx.2.le⟩, by nlinarith [sq_nonneg (1+y), hy.2]⟩
  · refine ⟨1, 1-x, Or.inr rfl, sub_pos.mpr hx.2, ?_, ?_, ?_⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
    · nlinarith [hx.2]
    · rw [uIcc_of_ge hx.2.le]
      intro y hy
      exact ⟨⟨hx.1.le.trans hy.1, hy.2⟩, by nlinarith [sq_nonneg (1-y), hy.1]⟩

variable {Q f T Q' f' T' : ℝ → ℝ}

private theorem TData.integrable (h : TData Q f T) {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) :
    IntervalIntegrable (fun y => Q y ^ 3 * f y) MeasureTheory.volume a x :=
  (((h.cq.pow 3).mul h.cf).mono (uIcc_subset_Icc ha hx)).intervalIntegrable

private theorem TData.at_endpoint (h : TData Q f T) {a x : ℝ}
    (ha : a = -1 ∨ a = 1) (hx : x ∈ J) :
    Q x ^ 4 * T x = ∫ y in a..x, Q y ^ 3 * f y := by
  rcases ha with rfl | rfl
  · exact h.eqn x hx
  · have hi := intervalIntegral.integral_add_adjacent_intervals
      (h.integrable (a := -1) (by norm_num) (Ioo_subset_Icc_self hx))
      (h.integrable (x := 1) (Ioo_subset_Icc_self hx) (by norm_num))
    rw [h.zero] at hi
    rw [h.eqn x hx, intervalIntegral.integral_symm x 1]
    exact eq_neg_of_add_eq_zero_left hi

private theorem TData.qabs (h : TData Q f T) {y r : ℝ}
    (hy : y ∈ I) (hr : 1-y^2 ≤ 2*r) : |Q y| ≤ 0.72*r := by
  have hy2 : 0 ≤ 1-y^2 := by nlinarith [hy.1, hy.2]
  rw [abs_of_nonneg (le_trans (by positivity) (h.qb y hy).1)]
  linarith [(h.qb y hy).2]

/-- The length of the short interval supplies the fourth power of r needed
to cancel the denominator, uniformly up to either endpoint. -/
theorem t_bound (h : TData Q f T) (x : ℝ) (hx : x ∈ I) : |T x| ≤ 0.35 := by
  refine t_extend h.ct ?_ x hx
  intro z hz
  obtain ⟨a, r, ha, hr, hlen, hl, hs⟩ := t_segment hz
  have hq : r/3 ≤ |Q z| := by
    apply le_trans _ (le_abs_self _)
    linarith [(h.qb z (Ioo_subset_Icc_self hz)).1]
  have hi : |Q z ^ 4 * T z| ≤ ((0.72*r)^3 * 0.0084) * |z-a| := by
    rw [h.at_endpoint ha hz, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    obtain ⟨hy', hr'⟩ := hs y (uIoc_subset_uIcc hy)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.qabs hy' hr') 3)
      (h.fb y hy') (abs_nonneg _) (by positivity)
  rw [hlen, abs_mul, abs_pow] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (r/3)^4 by positivity)
  calc
    (r/3)^4 * |T z| ≤ |Q z|^4 * |T z| := by gcongr
    _ ≤ _ := hi
    _ ≤ (r/3)^4 * 0.35 := by linarith [show 0 ≤ r^4 by positivity]

private theorem t_product_diff (a b c d : ℝ) :
    |a*b - c*d| ≤ |a| * |b-d| + |a-c| * |d| := by
  rw [← abs_mul, ← abs_mul, show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  exact abs_add_le _ _

private theorem t_pow_diff {a b A D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A)
    (hd : |a-b| ≤ D) (n : ℕ) : |a^n-b^n| ≤ D * n * A ^ (n-1) := by
  have hm := max_le ha hb
  have hA := (abs_nonneg a).trans ha
  have hD := (abs_nonneg _).trans hd
  apply (abs_pow_sub_pow_le a b n).trans
  gcongr

/-- Control the difference of two short integrals, then the change in Q⁴ at
their common evaluation point. Both errors are proportional to r⁴ d. -/
theorem t_diff {d : ℝ} (h : TData Q f T) (h' : TData Q' f' T') (hd : 0 ≤ d)
    (hq : ∀ y ∈ I, |Q y - Q' y| ≤ 0.0003 * (1-y^2) * d)
    (hf : ∀ y ∈ I, |f y - f' y| ≤ 0.015 * d)
    (x : ℝ) (hx : x ∈ I) : |T x - T' x| ≤ 0.6 * d := by
  refine t_extend (F := fun y => T y - T' y) (h.ct.sub h'.ct) ?_ x hx
  intro z hz
  obtain ⟨a, r, ha, hr, hlen, hl, hs⟩ := t_segment hz
  have haz : a ∈ I := by rcases ha with rfl|rfl <;> norm_num
  have hzi := Ioo_subset_Icc_self hz
  have hp (y : ℝ) (hy : y ∈ uIcc a z) (n : ℕ) :
      |Q y ^ n - Q' y ^ n| ≤ (0.0006*r*d) * n * (0.72*r)^(n-1) := by
    obtain ⟨hy', hr'⟩ := hs y hy
    apply t_pow_diff (h.qabs hy' hr') (h'.qabs hy' hr')
    apply (hq y hy').trans
    exact mul_le_mul_of_nonneg_right (by linarith) hd
  have hqz : r/3 ≤ |Q z| := by
    apply le_trans _ (le_abs_self _)
    linarith [(h.qb z hzi).1]
  have hi : |Q z ^ 4 * T z - Q' z ^ 4 * T' z| ≤
      ((0.72*r)^3 * (0.015*d) + (0.0006*r*d * 3 * (0.72*r)^2) * 0.0084) * |z-a| := by
    rw [h.at_endpoint ha hz, h'.at_endpoint ha hz,
      ← intervalIntegral.integral_sub (h.integrable haz hzi) (h'.integrable haz hzi),
      ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hyu := uIoc_subset_uIcc hy
    obtain ⟨hy', hr'⟩ := hs y hyu
    have hp3 := hp y hyu 3
    simp only [Nat.cast_ofNat, show (3:ℕ)-1 = 2 by rfl] at hp3
    rw [Real.norm_eq_abs]
    apply (t_product_diff (Q y ^ 3) (f y) (Q' y ^ 3) (f' y)).trans
    rw [abs_pow]
    exact add_le_add
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.qabs hy' hr') 3)
        (hf y hy') (abs_nonneg _) (by positivity))
      (mul_le_mul hp3 (h'.fb y hy') (abs_nonneg _) (by positivity))
  rw [hlen] at hi
  have hp4 := hp z right_mem_uIcc 4
  simp only [Nat.cast_ofNat, show (4:ℕ)-1 = 3 by rfl] at hp4
  have hj : |Q z ^ 4 * (T z - T' z)| ≤ |Q z ^ 4 * T z - Q' z ^ 4 * T' z| +
      |Q z ^ 4 - Q' z ^ 4| * |T' z| := by
    rw [← abs_mul, show Q z ^ 4 * (T z - T' z) =
      (Q z ^ 4 * T z - Q' z ^ 4 * T' z) - (Q z ^ 4 - Q' z ^ 4) * T' z by ring]
    exact abs_sub _ _
  rw [abs_mul, abs_pow] at hj
  apply le_of_mul_le_mul_left _ (show 0 < (r/3)^4 by positivity)
  calc
    (r/3)^4 * |T z - T' z| ≤ |Q z|^4 * |T z - T' z| := by gcongr
    _ ≤ _ := hj
    _ ≤ _ := add_le_add hi (mul_le_mul hp4 (t_bound h' z hzi) (abs_nonneg _) (by positivity))
    _ ≤ (r/3)^4 * (0.6*d) := by linarith [show 0 ≤ r^4 * d by positivity]

#print axioms t_bound
#print axioms t_diff
end
end FP
