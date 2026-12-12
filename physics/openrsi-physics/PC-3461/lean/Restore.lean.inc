/-- The differentiated system at ε = 1/10000. The last field fixes the
integration constant at the center of the interval. -/
structure RestoreInput (G Q w : ℝ → ℝ) : Prop where
  posG : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < G x
  posQ : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < Q x
  diffQ : ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ Q x
  diffw : ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ w x
  qSecond : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv Q) (-2 + 6 * G x) x
  gThird : ∀ x ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (iteratedDeriv 2 G) (G x * w x / 10000) x
  weighted : ∀ x ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (fun y => Q y ^ 4 * deriv w y) ((6 - 28 * G x) * Q x ^ 3 * w x) x
  wZero : w 0 = 1
  center : iteratedDeriv 2 G 0 = -(Q 0 * deriv w 0 + 3 * deriv Q 0) / 100000

/-- Differentiate the residual using the quotient (Q⁴w′)/Q³ on the interior.
Its value at zero eliminates the extra constant in the differentiated system. -/
theorem restore_constant (G Q w : ℝ → ℝ) (h : RestoreInput G Q w)
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Q x * deriv w x + 3 * deriv Q x * w x + 100000 * iteratedDeriv 2 G x = 0 := by
  let F := fun t => Q t ^ 4 * deriv w t / Q t ^ 3 + 3 * deriv Q t * w t +
    100000 * iteratedDeriv 2 G t
  have hF : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have hQ := (h.posQ t ht).ne'
    have hfirst := (h.weighted t ht).fun_div ((h.diffQ t ht).hasDerivAt.fun_pow 3)
      (pow_ne_zero 3 hQ)
    have hsecond := ((h.qSecond t ht).const_mul 3).fun_mul (h.diffw t ht).hasDerivAt
    refine ((hfirst.fun_add hsecond).fun_add ((h.gThird t ht).const_mul 100000)).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ F (Ioo (-1 : ℝ) 1) :=
    fun t ht => (hF t ht).differentiableAt.differentiableWithinAt
  have hzero : EqOn (deriv F) 0 (Ioo (-1 : ℝ) 1) := fun _ ht => (hF _ ht).deriv
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero hx h0
  have hcancel (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      Q t ^ 4 * deriv w t / Q t ^ 3 = Q t * deriv w t := by
    have hQ := (h.posQ t ht).ne'
    field_simp
  dsimp [F] at heq
  rw [hcancel x hx, hcancel 0 h0, h.wZero, h.center] at heq
  linarith

/-- Both original scalar equations with Λ = -1 and c = 1, together with the
central value of G‴ used to exclude affine functions. -/
theorem restore (G Q w : ℝ → ℝ) (h : RestoreInput G Q w) :
    (∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => Q t ^ 3 * iteratedDeriv 3 G t / G t)
        (-10 * Q x ^ 2 * iteratedDeriv 2 G x) x ∧
      iteratedDeriv 2 Q x = -2 + 6 * G x) ∧
    iteratedDeriv 3 G 0 = G 0 / 10000 := by
  have h3 (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      iteratedDeriv 3 G x = G x * w x / 10000 := by
    rw [iteratedDeriv_succ]
    exact (h.gThird x hx).deriv
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · have hm := (((h.diffQ x hx).hasDerivAt.fun_pow 3).fun_mul
      (h.diffw x hx).hasDerivAt).div_const 10000
    have he : HasDerivAt (fun t => Q t ^ 3 * w t / 10000)
        (-10 * Q x ^ 2 * iteratedDeriv 2 G x) x := by
      refine hm.congr_deriv ?_
      norm_num
      linear_combination (Q x ^ 2 / 10000) * restore_constant G Q w h x hx
    apply he.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [h3 t ht]
    have hG := (h.posG t ht).ne'
    field_simp
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h.qSecond x hx).deriv
  · rw [h3 0 (by norm_num), h.wZero, mul_one]

/-- Fundamental theorem of calculus with either a central or an endpoint
base point. No differentiability across the ends is assumed. -/
private theorem restore_ftc {f : ℝ → ℝ} {a x : ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (ha : a ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => ∫ y in a..z, f y) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.mono (uIcc_subset_Icc ha (Ioo_subset_Icc_self hx))).intervalIntegrable
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Lower the exponent of the polynomial Volterra kernel by one. -/
private theorem restore_moment {f : ℝ → ℝ} {x : ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, (x - y) * f y) =
    x * (∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..x, y * f y := by
  have hf' := hf.mono (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (Ioo_subset_Icc_self hx))
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (f := fun y => x * f y) (g := fun y => y * f y)
    (continuousOn_const.mul hf').intervalIntegrable
    (continuousOn_id.mul hf').intervalIntegrable, intervalIntegral.integral_const_mul]

private theorem restore_moment_one {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, (z - y) * f y) (∫ y in (0 : ℝ)..x, f y) x := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm := ((hasDerivAt_id' x).fun_mul (restore_ftc hf h0 hx)).fun_sub
    (restore_ftc (continuousOn_id.mul hf) h0 hx)
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact restore_moment hf hz

private theorem restore_moment_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => ∫ y in (0 : ℝ)..z, (z - y) ^ 2 * f y)
      (2 * ∫ y in (0 : ℝ)..x, (x - y) * f y) x := by
  have hm := ((hasDerivAt_id' x).fun_mul (restore_moment_one hf hx)).fun_sub
    (restore_moment_one (continuousOn_id.mul hf) hx)
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.mul_apply, id_eq, restore_moment hf hx]
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    have hf' := hf.mono (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      (Ioo_subset_Icc_self hz))
    have hker : ContinuousOn (fun y => z - y) (uIcc 0 z) :=
      continuousOn_const.sub continuousOn_id
    simp only [Pi.mul_apply, id_eq]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (f := fun y => z * ((z - y) * f y)) (g := fun y => (z - y) * (y * f y))
      (continuousOn_const.mul (hker.mul hf')).intervalIntegrable
      (hker.mul (continuousOn_id.mul hf')).intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro y _
    ring

/-- Integral equations after cancellation of the weighted mean. The constants
a and b allow any affine part in the Dirichlet solve for Q. The constant
term of G absorbs the subtracted mean of β. -/
structure RestoreIntegrals (G Q w T : ℝ → ℝ) : Prop where
  posG : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < G x
  posQ : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < Q x
  contG : ContinuousOn G (Icc (-1 : ℝ) 1)
  contQ : ContinuousOn Q (Icc (-1 : ℝ) 1)
  contw : ContinuousOn w (Icc (-1 : ℝ) 1)
  contT : ContinuousOn T (Icc (-1 : ℝ) 1)
  qIntegral : ∃ a b : ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1,
    Q x = a + b * x + ∫ y in (0 : ℝ)..x, (x - y) * (-2 + 6 * G y)
  gIntegral : ∃ d : ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1, G x = d +
    (-(Q 0 * T 0 + 3 * deriv Q 0) / 10 * x ^ 2 +
      ∫ y in (0 : ℝ)..x, (x - y) ^ 2 * (G y * w y)) / 20000
  wIntegral : ∀ x ∈ Ioo (-1 : ℝ) 1, w x = 1 + ∫ y in (0 : ℝ)..x, T y
  tIntegral : ∀ x ∈ Ioo (-1 : ℝ) 1,
    Q x ^ 4 * T x = ∫ y in (-1 : ℝ)..x, (6 - 28 * G y) * Q y ^ 3 * w y

private theorem restore_dw (G Q w T : ℝ → ℝ) (h : RestoreIntegrals G Q w T)
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : HasDerivAt w (T x) x := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  apply ((restore_ftc h.contT (Ioo_subset_Icc_self h0) hx).const_add 1).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  exact h.wIntegral z hz

theorem restore_t_zero (G Q w T : ℝ → ℝ) (h : RestoreIntegrals G Q w T) :
    deriv w 0 = T 0 :=
  (restore_dw G Q w T h 0 (by norm_num)).deriv

private theorem restore_dG (G Q w T : ℝ → ℝ) (h : RestoreIntegrals G Q w T)
    (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt G ((-(Q 0 * T 0 + 3 * deriv Q 0) / 10 * x +
      ∫ y in (0 : ℝ)..x, (x - y) * (G y * w y)) / 10000) x := by
  obtain ⟨d, hg⟩ := h.gIntegral
  let C := -(Q 0 * T 0 + 3 * deriv Q 0) / 10
  let u := fun y => G y * w y
  have hu : ContinuousOn u (Icc (-1 : ℝ) 1) := h.contG.mul h.contw
  have hm := (((((hasDerivAt_id' x).fun_pow 2).const_mul C).fun_add
    (restore_moment_two hu hx)).div_const 20000).const_add d
  refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
  · norm_num
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact hg z hz

theorem restore_first_zero (G Q w T : ℝ → ℝ) (h : RestoreIntegrals G Q w T) :
    deriv G 0 = 0 := by
  simp [(restore_dG G Q w T h 0 (by norm_num)).deriv]

/-- A continuous solution of the integral equations satisfies the
differentiated system and has the required central values. -/
theorem restore_of_integrals (G Q w T : ℝ → ℝ) (h : RestoreIntegrals G Q w T) :
    RestoreInput G Q w := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hw := restore_dw G Q w T h
  have hG := restore_dG G Q w T h
  obtain ⟨a, b, hq⟩ := h.qIntegral
  let f := fun y => -2 + 6 * G y
  have hf : ContinuousOn f (Icc (-1 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul h.contG)
  have hQ (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt Q (b + ∫ y in (0 : ℝ)..x, f y) x := by
    have hm := (((hasDerivAt_id' x).const_mul b).const_add a).fun_add (restore_moment_one hf hx)
    refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact hq z hz
  let C := -(Q 0 * T 0 + 3 * deriv Q 0) / 10
  let u := fun y => G y * w y
  have hu : ContinuousOn u (Icc (-1 : ℝ) 1) := h.contG.mul h.contw
  have hG2 (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      iteratedDeriv 2 G x = (C + ∫ y in (0 : ℝ)..x, u y) / 10000 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hm := (((hasDerivAt_id' x).const_mul C).fun_add (restore_moment_one hu hx)).div_const 10000
    apply HasDerivAt.deriv
    refine (hm.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact (hG z hz).deriv
  refine ⟨h.posG, h.posQ, fun x hx => (hQ x hx).differentiableAt,
    fun x hx => (hw x hx).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply ((restore_ftc hf (Ioo_subset_Icc_self h0) hx).const_add b).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (hQ z hz).deriv
  · intro x hx
    apply (((restore_ftc hu (Ioo_subset_Icc_self h0) hx).const_add C).div_const
      10000).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact hG2 z hz
  · intro x hx
    have hfT : ContinuousOn (fun y => (6 - 28 * G y) * Q y ^ 3 * w y) (Icc (-1 : ℝ) 1) :=
      ((continuousOn_const.sub (continuousOn_const.mul h.contG)).mul (h.contQ.pow 3)).mul h.contw
    apply (restore_ftc hfT (a := -1) (by norm_num) hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    rw [(hw z hz).deriv]
    exact h.tIntegral z hz
  · simp [h.wIntegral 0 h0]
  · rw [hG2 0 h0, (hw 0 h0).deriv, intervalIntegral.integral_same]
    dsimp [C]
    ring

/-- Weighted averages on the closed interval. -/
def restoreMean (ρ f : ℝ → ℝ) : ℝ :=
  (∫ y in (-1 : ℝ)..1, ρ y * f y) / (∫ y in (-1 : ℝ)..1, ρ y)

def restoreBeta (G Q w T : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-(Q 0 * T 0 + 3 * deriv Q 0) / 10 * x ^ 2 +
    ∫ y in (0 : ℝ)..x, (x - y) ^ 2 * (G y * w y)) / 2

def restoreAlpha (G Q w : ℝ → ℝ) : ℝ :=
  restoreMean (fun y => Q y ^ 3) (fun y => (6 - 28 * G y) * w y)

/-- Centered fixed point identities with g eliminated via G = 3/14 + g/10000.
The two subtracted means are both present in these assumptions. -/
structure CenteredIntegrals (G Q w T : ℝ → ℝ) : Prop where
  posG : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < G x
  posQ : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < Q x
  posw : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < w x
  contG : ContinuousOn G (Icc (-1 : ℝ) 1)
  contQ : ContinuousOn Q (Icc (-1 : ℝ) 1)
  contw : ContinuousOn w (Icc (-1 : ℝ) 1)
  contT : ContinuousOn T (Icc (-1 : ℝ) 1)
  qIntegral : ∃ a b : ℝ, ∀ x ∈ Ioo (-1 : ℝ) 1,
    Q x = a + b * x + ∫ y in (0 : ℝ)..x, (x - y) * (-2 + 6 * G y)
  gIntegral : ∀ x ∈ Ioo (-1 : ℝ) 1, G x = 3 / 14 + (restoreBeta G Q w T x -
    restoreMean (fun y => Q y ^ 3 * w y) (restoreBeta G Q w T)) / 10000
  wIntegral : ∀ x ∈ Ioo (-1 : ℝ) 1, w x = 1 + ∫ y in (0 : ℝ)..x, T y
  tIntegral : ∀ x ∈ Ioo (-1 : ℝ) 1, Q x ^ 4 * T x =
    ∫ y in (-1 : ℝ)..x, Q y ^ 3 * ((6 - 28 * G y) * w y - restoreAlpha G Q w)

/-- Centering G with weight Q³w forces α = 0 at a fixed point. -/
theorem restore_alpha_zero (G Q w T : ℝ → ℝ) (h : CenteredIntegrals G Q w T) :
    restoreAlpha G Q w = 0 := by
  let ρ := fun y => Q y ^ 3 * w y
  let β := restoreBeta G Q w T
  let m := restoreMean ρ β
  let u := fun y => Q y ^ 3 * ((6 - 28 * G y) * w y)
  have hρ : ContinuousOn ρ (Icc (-1 : ℝ) 1) := (h.contQ.pow 3).mul h.contw
  have hu : ContinuousOn u (Icc (-1 : ℝ) 1) :=
    (h.contQ.pow 3).mul ((continuousOn_const.sub (continuousOn_const.mul h.contG)).mul h.contw)
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hpos : 0 < ∫ y in (-1 : ℝ)..1, ρ y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (hρ.intervalIntegrable_of_Icc hab.le) _ hab
    intro x hx
    exact mul_pos (pow_pos (h.posQ x hx) 3) (h.posw x hx)
  have hm : m * (∫ y in (-1 : ℝ)..1, ρ y) = ∫ y in (-1 : ℝ)..1, ρ y * β y :=
    div_mul_cancel₀ _ hpos.ne'
  have hi : (∫ y in (-1 : ℝ)..1, ρ y * β y) =
      ∫ y in (-1 : ℝ)..1, m * ρ y - (10000 / 28) * u y := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro y hy
    have hg : G y = 3 / 14 + (β y - m) / 10000 := h.gIntegral y hy
    dsimp [ρ, u]
    rw [hg]
    ring
  rw [intervalIntegral.integral_sub (f := fun y => m * ρ y) (g := fun y => (10000 / 28) * u y)
      ((continuousOn_const.mul hρ).intervalIntegrable_of_Icc hab.le)
      ((continuousOn_const.mul hu).intervalIntegrable_of_Icc hab.le),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm] at hi
  have hz : (∫ y in (-1 : ℝ)..1, u y) = 0 := by linarith
  change (∫ y in (-1 : ℝ)..1, u y) / (∫ y in (-1 : ℝ)..1, Q y ^ 3) = 0
  rw [hz, zero_div]

theorem centered_to_integrals (G Q w T : ℝ → ℝ) (h : CenteredIntegrals G Q w T) :
    RestoreIntegrals G Q w T := by
  refine ⟨h.posG, h.posQ, h.contG, h.contQ, h.contw, h.contT, h.qIntegral,
    ⟨3 / 14 - restoreMean (fun y => Q y ^ 3 * w y) (restoreBeta G Q w T) / 10000, ?_⟩,
    h.wIntegral, ?_⟩
  · intro x hx
    rw [h.gIntegral x hx]
    unfold restoreBeta
    ring
  · intro x hx
    rw [h.tIntegral x hx, restore_alpha_zero G Q w T h]
    apply intervalIntegral.integral_congr
    intro y _
    ring

/-- Recovery from the centered integral system, conditional on a continuous
positive fixed point. -/
theorem restore_centered (G Q w T : ℝ → ℝ) (h : CenteredIntegrals G Q w T) :
    (∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun t => Q t ^ 3 * iteratedDeriv 3 G t / G t)
        (-10 * Q x ^ 2 * iteratedDeriv 2 G x) x ∧
      iteratedDeriv 2 Q x = -2 + 6 * G x) ∧
    iteratedDeriv 3 G 0 = G 0 / 10000 :=
  restore G Q w (restore_of_integrals G Q w T (centered_to_integrals G Q w T h))

#print axioms restore_centered

/-- At the center, estimating the integral on [-1, 0] suffices. No
singular quotient at an endpoint occurs in this estimate. -/
theorem restore_t_bound {G Q w T : ℝ → ℝ} (h : RestoreIntegrals G Q w T)
    (g : ∀ x ∈ Icc (-1 : ℝ) 1, |G x - 3/14| ≤ 0.0001)
    (hw : ∀ x ∈ Icc (-1 : ℝ) 1, 0.5 ≤ w x ∧ w x ≤ 1.5)
    (q : ∀ x ∈ Icc (-1 : ℝ) 1, |Q x - 5/14 * (1-x^2)| ≤ 0.0003 * (1-x^2)) :
    |T 0| < 0.072 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hq0 : (1 : ℝ) / 3 ≤ |Q 0| := by
    apply le_trans _ (le_abs_self _)
    linarith [abs_le.mp (q 0 (Ioo_subset_Icc_self h0))]
  have hb : |Q 0 ^ 4 * T 0| ≤ 0.0028 * 0.4 ^ 3 * 1.5 * |(0 : ℝ) - (-1)| := by
    rw [h.tIntegral 0 h0, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    have hx' : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.trans (by norm_num)⟩
    have hg : |6 - 28 * G x| ≤ 0.0028 := by
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (g x hx')]
    have hq : |Q x| ≤ 0.4 := by
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp (q x hx'), hx'.1, hx'.2, sq_nonneg x]
    have hw' : |w x| ≤ 1.5 := by
      rw [abs_le]
      constructor <;> linarith [hw x hx']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    gcongr
  rw [abs_mul, abs_pow] at hb
  norm_num at hb
  have hl : ((1 : ℝ) / 3) ^ 4 * |T 0| ≤ |Q 0| ^ 4 * |T 0| := by gcongr
  linarith

#print axioms restore_t_bound
