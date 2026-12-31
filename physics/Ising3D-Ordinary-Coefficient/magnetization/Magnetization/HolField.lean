import Ising.PaperII.Pressure.Analyticity.Series
import Ising.PaperII.ClosedForms.Moments.Row
import Ising.PaperII.MagneticField.Response.Field
import Magnetization.TorusField
import Magnetization.RealRow
import Magnetization.HolFieldRoots

/-!
# The magnetic field on the open right half-plane

The Taylor coefficients of the periodic magnetization are bounded independently
of the side length. At every fixed positive order they stabilize to twice the
LLQS Newton sum, i.e. to minus twice the activity coefficient of Section 3.
The geometric majorant gives local uniform convergence in the activity disk.
Pulling back by `exp (-2h)` and applying the complex Weierstrass theorem gives
local uniform convergence of every field derivative.
-/

open Filter Topology Metric Ising3D IsingGalois Polynomial

noncomputable section
namespace Magnetization

/-- The periodic logarithmic derivative at complex field `h`, with side `L`. -/
def torusHolMag (L : ℕ) [NeZero L] (K : ℝ) (h : ℂ) : ℂ :=
  p2H_resp L K (Complex.exp (-2 * h))

/-- The bulk series in the high-field activity, with `G j = -u j`. -/
def holMag (y : ℝ) (h : ℂ) : ℂ :=
  1 + 2 * ∑' j : ℕ, (aeval y (G (j + 1)) : ℝ) * Complex.exp (-2 * h) ^ (j + 1)

private def magCoeff (g : ℕ → ℝ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => 2 * (g (j + 1) : ℂ)

private def torusCoeff (L : ℕ) [NeZero L] (K : ℝ) : ℕ → ℂ :=
  magCoeff (fun j ↦ -p2H_HR L K j / (L : ℝ) ^ 3)

private def bulkCoeff (y : ℝ) : ℕ → ℂ :=
  magCoeff (fun j ↦ aeval y (G j))

private theorem torusCoeff_bound (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    ‖torusCoeff L K j‖ * (1 : ℝ) ^ j ≤ 2 := by
  have hL : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
  cases j with
  | zero => norm_num [torusCoeff, magCoeff]
  | succ j =>
    rw [torusCoeff, magCoeff, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hL, one_pow, mul_one]
    exact mul_le_of_le_one_right two_pos.le ((div_le_one hL).mpr (p2H_HR_abs_le L K hK _))

private theorem torusCoeff_stable {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) :
    Tendsto (fun L : ℕ ↦ torusCoeff (L+1) (couplingOf y) j) atTop (𝓝 (bulkCoeff y j)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2*j)] with L hL
  cases j with
  | zero => rfl
  | succ j =>
    have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
    rw [torusCoeff, bulkCoeff, magCoeff, magCoeff, neg_div,
      torusRootMeasure_cos _ _ hK _ (by omega), neg_neg,
      torusRootMeasure_cos_stable hy _ _ (by omega) (by omega)]

private theorem torusCoeff_series (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : ‖z‖ < 1) : p2M_ser (torusCoeff L K) z = p2H_resp L K z := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs := ((p2H_resp_analytic L K hK).2.2 z hz).mul_left (-2 / (L : ℂ) ^ 3)
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  convert hs using 1
  · funext j
    rw [torusCoeff, magCoeff]
    push_cast
    ring
  · simp only [Finset.range_one, Finset.sum_singleton, torusCoeff, magCoeff, pow_zero, mul_one]
    field_simp
    ring


private theorem activity_mem {h : ℂ} (hh : 0 < h.re) : ‖Complex.exp (-2 * h)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa using (show -2 * h.re < 0 by linarith)

private theorem activity_maps :
    Set.MapsTo (fun h : ℂ ↦ Complex.exp (-2 * h)) {h | 0 < h.re} (ball 0 1) :=
  fun _ hh ↦ mem_ball_zero_iff.mpr (activity_mem hh)

private theorem field_open : IsOpen {h : ℂ | 0 < h.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem activity_analytic :
    AnalyticOnNhd ℂ (fun h : ℂ ↦ Complex.exp (-2 * h)) {h | 0 < h.re} :=
  DifferentiableOn.analyticOnNhd (by fun_prop) field_open

private theorem bulkCoeff_bound {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) :
    ‖bulkCoeff y j‖ * (1 : ℝ) ^ j ≤ 2 :=
  le_of_tendsto' ((torusCoeff_stable hy j).norm.mul_const _) fun _ ↦
    torusCoeff_bound _ (p2F_K_nonneg y hy) _

private theorem bulkCoeff_series {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) {h : ℂ}
    (hh : 0 < h.re) :
    p2M_ser (bulkCoeff y) (Complex.exp (-2 * h)) = holMag y h := by
  have hs := (p2M_ser_summable _ _ _ (bulkCoeff_bound hy) _ (activity_mem hh)).of_norm
  rw [p2M_ser, hs.tsum_eq_zero_add, holMag, ← tsum_mul_left]
  simp only [bulkCoeff, magCoeff, pow_zero, mul_one, mul_assoc]

/-- On the whole open half-plane, the actual periodic magnetizations converge
locally uniformly to the series with the stabilized activity coefficients. -/
theorem tendsto_torusHolMag {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    TendstoLocallyUniformlyOn (fun L : ℕ ↦ torusHolMag (L + 1) (couplingOf y))
      (holMag y) atTop {h : ℂ | 0 < h.re} := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  have ht := (p2M_ser_tendsto _ _ 1 2 one_pos
    (.of_forall fun L ↦ torusCoeff_bound (L+1) hK) (torusCoeff_stable hy)).2
  refine ((ht.comp _ activity_maps (by fun_prop)).congr ?_).congr_right ?_
  · exact fun L _ hh ↦ torusCoeff_series (L+1) hK (activity_mem hh)
  · exact fun _ hh ↦ bulkCoeff_series hy hh

theorem torusHolMag_analytic (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) :
    AnalyticOnNhd ℂ (torusHolMag L K) {h : ℂ | 0 < h.re} :=
  (p2H_resp_analytic L K hK).1.comp activity_analytic activity_maps

theorem holMag_analytic {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (holMag y) {h : ℂ | 0 < h.re} :=
  ((tendsto_torusHolMag hy).differentiableOn (.of_forall fun L ↦
    (torusHolMag_analytic (L+1) (p2F_K_nonneg y hy)).differentiableOn)
      field_open).analyticOnNhd field_open


private theorem analytic_iterated_field {F : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ F {h : ℂ | 0 < h.re}) (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k F) {h : ℂ | 0 < h.re} := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem tendsto_field_derivatives {ι : Type*} {p : Filter ι}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (ht : TendstoLocallyUniformlyOn F f p {h : ℂ | 0 < h.re})
    (ha : ∀ i, AnalyticOnNhd ℂ (F i) {h : ℂ | 0 < h.re}) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv k (F i)) (iteratedDeriv k f)
      p {h : ℂ | 0 < h.re} := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ht
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (.of_forall fun i ↦
      (analytic_iterated_field (ha i) k).differentiableOn) field_open

/-- Section 3. Every order of complex field differentiation commutes with
the thermodynamic limit, locally uniformly for `Re h > 0`. -/
theorem tendsto_torusHolMag_iteratedDeriv {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun L : ℕ ↦ iteratedDeriv k (torusHolMag (L + 1) (couplingOf y)))
      (iteratedDeriv k (holMag y)) atTop {h : ℂ | 0 < h.re} :=
  tendsto_field_derivatives (tendsto_torusHolMag hy)
    (fun L ↦ torusHolMag_analytic (L+1) (p2F_K_nonneg y hy)) k


/-- Restriction to the real axis gives the finite spin mean. -/
theorem torusHolMag_real (L : ℕ) [NeZero L] (K h : ℝ) :
    torusHolMag L K h = (p2E_mag L K h : ℂ) := by
  simpa [torusHolMag, Complex.ofReal_exp] using (p2H_resp_real L K h).1

/-- The stabilized series is the pressure derivative at positive real field.
Uniqueness of the limit on the even subsequence identifies the bulk value. -/
theorem holMag_real {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    holMag y h = (magnetization y h : ℂ) := by
  have ht := (tendsto_torusHolMag hy).tendsto_at (a := (h : ℂ)) hh
  have he : Tendsto (fun N : ℕ ↦ 2 * N + 3) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n ≤ 2 * n + 3; omega) tendsto_id
  have hm := (Complex.continuous_ofReal.tendsto _).comp (tendsto_torusMag hy hh)
  refine tendsto_nhds_unique (ht.comp he) (hm.congr fun N ↦ ?_)
  simp only [Function.comp_apply, torusHolMag_real, torusMag_eq, show 2 * N + 3 + 1 =
    2 * (N + 2) by omega]


private theorem field_derivatives_real {F : ℂ → ℂ} {f : ℝ → ℝ}
    (ha : AnalyticOnNhd ℂ F {h : ℂ | 0 < h.re})
    (he : ∀ h : ℝ, 0 < h → F h = (f h : ℂ)) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    iteratedDeriv k F h = ((iteratedDeriv k f h : ℝ) : ℂ) := by
  induction k generalizing h with
  | zero => simpa only [iteratedDeriv_zero] using he h hh
  | succ k ih =>
    have hd := (analytic_iterated_field ha k (h : ℂ) hh).differentiableAt.hasDerivAt
    have heq : (fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ)) =ᶠ[𝓝 h]
        (fun t : ℝ ↦ iteratedDeriv k F t) := by
      filter_upwards [Ioi_mem_nhds hh] with t ht using (ih ht).symm
    have hd' : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k F) h).re h :=
      hd.real_of_complex.congr_of_eventuallyEq (by
        filter_upwards [heq] with t ht
        exact (congrArg Complex.re ht))
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hd'.deriv]
    exact (hd.comp_ofReal.congr_of_eventuallyEq heq).unique hd'.ofReal_comp

/-- On the positive axis all complex derivatives recover the corresponding
real field derivatives of the thermodynamic magnetization. -/
theorem holMag_iteratedDeriv_real {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hh : 0 < h) (k : ℕ) :
    iteratedDeriv k (holMag y) h = ((iteratedDeriv k (magnetization y) h : ℝ) : ℂ) :=
  field_derivatives_real (holMag_analytic hy) (fun _ ht ↦ holMag_real hy ht) k hh


/-- Local uniform convergence also holds for the real spin observables of
the periodic model, with every real field derivative. -/
theorem tendsto_periodic_iteratedDeriv {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun L : ℕ ↦ iteratedDeriv k (p2E_mag (L + 1) (couplingOf y)))
      (iteratedDeriv k (magnetization y)) atTop (Set.Ioi (0 : ℝ)) := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  have ht := (tendsto_torusHolMag_iteratedDeriv hy k).comp Complex.ofReal
    (t := Set.Ioi (0 : ℝ)) (fun _ hh ↦ hh) Complex.continuous_ofReal.continuousOn
  refine ((Complex.uniformContinuous_re.comp_tendstoLocallyUniformlyOn ht).congr
    ?_).congr_right ?_
  · intro L h hh
    exact congrArg Complex.re (field_derivatives_real (torusHolMag_analytic (L+1) hK)
      (f := p2E_mag (L + 1) (couplingOf y)) (fun x _ ↦ torusHolMag_real _ _ x) k hh)
  · intro h hh
    exact congrArg Complex.re (holMag_iteratedDeriv_real hy hh k)

private theorem field_radius (h : ℝ) :
    (1 - Real.tanh h) / (1 + Real.tanh h) = Real.exp (-2 * h) := by
  have hc := (Real.cosh_pos h).ne'
  have hp : 1 + Real.tanh h = Real.exp h / Real.cosh h := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh, add_div, div_self hc]
  have hm : 1 - Real.tanh h = Real.exp (-h) / Real.cosh h := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div, div_self hc]
  rw [hp, hm, div_div_div_cancel_right₀ hc, ← Real.exp_sub]
  ring_nf

private theorem torusHolMag_phase (L : ℕ) [NeZero L] {K h : ℝ}
    (hK : 0 ≤ K) (hh : 0 < h) (φ : ℝ) :
    (torusHolMag L K (h + φ * Complex.I / 2)).re =
      p2H_prho L K (Real.exp (-2 * h)) (Circle.exp φ : ℂ).arg := by
  have he : Complex.exp (-2 * ((h : ℂ) + φ * Complex.I / 2)) =
      (Real.exp (-2 * h) : ℝ) * Complex.exp ((-φ : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hρ : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := p2H_prho_tsum L K hK (Real.exp (-2 * h)) (Real.exp_pos _).le hρ
  have hneg : p2H_prho L K (Real.exp (-2 * h)) (-φ) = p2H_prho L K (Real.exp (-2 * h)) φ := by
    simp only [hs, mul_neg, Real.cos_neg]
  rw [torusHolMag, he]
  refine hneg.trans ?_
  rw [p2H_prho, p2H_prho, p2H_exp_arg _ (Circle.norm_coe _), Circle.coe_exp]

/-- The real part of the common complex-field magnetization is the angular
Poisson convolution, with the normalization of equation (poisson). -/
theorem holMag_poisson {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) (φ : ℝ) :
    (holMag y (h + φ * Complex.I / 2)).re =
      ∫ w, poisson (Real.tanh h) (Circle.exp φ) w ∂(exAG_mu (couplingOf y)) := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  have hu : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
  have hp := torus_phase_convergence _ hK hu (Real.tanh_lt_one _) (Circle.exp φ)
  rw [field_radius] at hp
  have hr : 0 < ((h : ℂ) + φ * Complex.I / 2).re := by simpa using hh
  have ht := (tendsto_torusHolMag hy).tendsto_at (a := h + φ * Complex.I / 2) hr
  exact tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp ht)
    (hp.congr fun L ↦ (torusHolMag_phase (L+1) hK hh φ).symm)


/-- In particular, the real part is minimized at the real field, even
after passing to infinite volume. -/
theorem holMag_minimum {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) (φ : ℝ) :
    magnetization y h ≤ (holMag y (h + φ * Complex.I / 2)).re := by
  have hK : 0 ≤ couplingOf y := p2F_K_nonneg y hy
  rw [← Complex.ofReal_re (magnetization y h), ← holMag_real hy hh]
  have hr : 0 < ((h : ℂ) + φ * Complex.I / 2).re := by simpa using hh
  have ht := tendsto_torusHolMag hy
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp (ht.tendsto_at (a := (h : ℂ)) hh))
    ((Complex.continuous_re.tendsto _).comp
      (ht.tendsto_at (a := h + φ * Complex.I / 2) hr)) ?_
  filter_upwards [eventually_ge_atTop 2] with L hL
  have h0 := torusHolMag_phase (L+1) hK hh 0
  simp only [Circle.exp_zero, Circle.coe_one, Complex.arg_one, Complex.ofReal_zero, zero_mul,
    zero_div, add_zero] at h0
  simp only [Function.comp_apply, h0, torusHolMag_phase (L+1) hK hh φ]
  exact torus_half_plane _ hK _ (by omega) _ (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith)) _

/-- The degree-`N` activity expansion with coefficients `g j = -u j`. -/
def holMagPartial (g : ℕ → ℝ) (N : ℕ) (h : ℂ) : ℂ :=
  1 + 2 * ∑ j ∈ Finset.range N, (g (j+1) : ℂ) * Complex.exp (-2 * h) ^ (j+1)

private theorem partial_derivatives {g : ℕ → ℝ} {F : ℂ → ℂ}
    (hb : ∀ j, ‖magCoeff g j‖ * (1 : ℝ) ^ j ≤ 2)
    (hs : ∀ h : ℂ, 0 < h.re → p2M_ser (magCoeff g) (Complex.exp (-2*h)) = F h) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N ↦ iteratedDeriv k (holMagPartial g N))
      (iteratedDeriv k F) atTop {h : ℂ | 0 < h.re} := by
  let c (N j : ℕ) : ℂ := if j ≤ N then magCoeff g j else 0
  have hc (N j : ℕ) : ‖c N j‖ * (1 : ℝ) ^ j ≤ 2 := by
    unfold c
    split
    · exact hb j
    · norm_num
  have ht (j : ℕ) : Tendsto (fun N ↦ c N j) atTop (𝓝 (magCoeff g j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with N hN using (ite_eq_left hN).symm
  apply tendsto_field_derivatives
  · have h := (p2M_ser_tendsto c _ 1 2 one_pos (.of_forall hc) ht).2
    refine ((h.comp _ activity_maps (by fun_prop)).congr ?_).congr_right (fun x hx ↦ hs x hx)
    intro N x _
    rw [Function.comp_apply, p2M_ser, tsum_eq_sum (s := Finset.range (N+1)) (by
      intro j hj
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
      simp [c, hj])]
    have he (j : ℕ) (hj : j ∈ Finset.range (N+1)) : c N j = magCoeff g j :=
      ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [Finset.sum_congr rfl (fun j hj ↦ congrArg (fun v ↦ v * Complex.exp (-2*x) ^ j)
      (he j hj)), Finset.sum_range_succ', holMagPartial]
    simp only [magCoeff, pow_zero, mul_one, mul_assoc, Finset.mul_sum]
    rw [add_comm]
  · intro N
    unfold holMagPartial
    exact DifferentiableOn.analyticOnNhd (by fun_prop) field_open

/-- Termwise field differentiation of the periodic activity series is valid
to every order, locally uniformly in the open half-plane. -/
theorem torusHolMag_series_derivatives (L : ℕ) [NeZero L] {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N ↦ iteratedDeriv k (holMagPartial (fun j ↦ -p2H_HR L K j / (L : ℝ) ^ 3) N))
      (iteratedDeriv k (torusHolMag L K)) atTop {h : ℂ | 0 < h.re} :=
  partial_derivatives (torusCoeff_bound L hK)
    (fun _ hh ↦ torusCoeff_series L hK (activity_mem hh)) k

/-- The differentiated bulk partial sums have the same locally uniform
limit as the corresponding derivatives of the periodic spin means. -/
theorem holMag_series_derivatives {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun N ↦ iteratedDeriv k (holMagPartial (fun j ↦ aeval y (G j)) N))
      (iteratedDeriv k (holMag y)) atTop {h : ℂ | 0 < h.re} :=
  partial_derivatives (bulkCoeff_bound hy) (fun _ hh ↦ bulkCoeff_series hy hh) k


/-- At the separate cold endpoint all positive activity coefficients vanish. -/
theorem activity_cold {m : ℕ} (hm : 0 < m) : aeval (0 : ℝ) (G m) = 0 := by
  have h := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (0 : ℤ) (exAE_q m)
  rw [map_zero, ← coeff_zero_eq_eval_zero, exAS_q_support m 0 (by positivity), map_zero] at h
  rw [ch_G_eq m hm, exAH_aeval_map_int, h]

/-- The constant-one convention is the value of the activity series itself. -/
theorem holMag_cold (h : ℂ) : holMag 0 h = 1 := by
  simp [holMag, activity_cold (Nat.succ_pos _)]


open MeasureTheory

/-- The circle measure in Section 3, including the cold uniform law. -/
def circleLaw (y : ℝ) : Measure Circle :=
  if y = 0 then uniformPhase else exAG_mu (couplingOf y)

/-- The positive residual on the circle before the spectral folding. -/
def angularResidual (y : ℝ) : Measure Circle :=
  circleLaw y - ENNReal.ofReal (M y) • uniformPhase

instance (y : ℝ) : IsProbabilityMeasure (circleLaw y) := by
  unfold circleLaw
  split <;> infer_instance

theorem circleLaw_split {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    angularResidual y + ENNReal.ofReal (M y) • uniformPhase = circleLaw y := by
  have : IsFiniteMeasure (ENNReal.ofReal (M y) • uniformPhase) :=
    ⟨by rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply Measure.sub_add_cancel_of_le
  rcases hy.1.eq_or_lt with h | h
  · subst y
    simp [M, circleLaw]
  · rw [M, circleLaw, ite_eq_right h.ne', ite_eq_right h.ne']
    exact uniformPhase_le_ising h hy.2

private theorem poisson_uniform {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (z : Circle) :
    (∫ w, poisson u z w ∂uniformPhase) = 1 := by
  refine Eq.trans ?_ (poisson_integral hu hu1 z)
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have he : fold (z / w) = fold (w / z) := by
    rw [← inv_div w z, fold, Circle.coe_inv_eq_conj, Complex.conj_re, fold]
  change poisson u z w = poisson u w z
  simp only [poisson, he]

/-- The angular representation holds at the cold endpoint as well. -/
theorem holMag_poisson_closed {y h : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (φ : ℝ) :
    (holMag y (h + φ * Complex.I / 2)).re =
      ∫ w, poisson (Real.tanh h) (Circle.exp φ) w ∂(circleLaw y) := by
  rcases hy.1.eq_or_lt with h0 | h0
  · subst y
    have hu : 0 < Real.tanh h := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
    simp only [holMag_cold, Complex.one_re, circleLaw, ite_true,
      poisson_uniform hu (Real.tanh_lt_one _)]
  · rw [circleLaw, ite_eq_right h0.ne']
    exact holMag_poisson ⟨h0, hy.2⟩ hh φ

private theorem poisson_subtract {μ ν : Measure Circle} [IsProbabilityMeasure μ]
    {m u : ℝ} (hm : 0 ≤ m) (hu : 0 < u) (hu1 : u < 1)
    (he : ν + ENNReal.ofReal m • uniformPhase = μ) (z : Circle) :
    (∫ w, poisson u z w ∂ν) = (∫ w, poisson u z w ∂μ) - m := by
  have hfix : Continuous (fun w : Circle ↦ (z, w)) := by fun_prop
  have hc := (poisson_continuous hu hu1).comp hfix
  simp only [Function.comp_def] at hc
  have hi : Integrable (poisson u z) μ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← he, integrable_add_measure] at hi
  rw [← he, integral_add_measure hi.1 hi.2, integral_smul_measure, poisson_uniform hu hu1,
    ENNReal.toReal_ofReal hm, smul_eq_mul, mul_one, add_sub_cancel_right]

/-- Equation (residual), at any phase and including the cold endpoint. -/
theorem angularResidual_poisson {y h : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (φ : ℝ) :
    (∫ w, poisson (Real.tanh h) (Circle.exp φ) w ∂(angularResidual y)) =
      (holMag y (h + φ * Complex.I / 2)).re - M y := by
  have hu : 0 < Real.tanh h := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hh) (Real.cosh_pos h)
  have hm : 0 ≤ M y := by
    rcases hy.1.eq_or_lt with h0 | h0
    · subst y
      simp [M]
    · rw [M, ite_eq_right h0.ne', chA_aux_spontaneousMag y h0 hy.2]
      exact spontaneousMagnetization_nonneg _
  rw [holMag_poisson_closed hy hh φ]
  exact poisson_subtract hm hu (Real.tanh_lt_one _) (circleLaw_split hy) _

/-- At phase zero the angular residual integrates to the real response. -/
theorem angularResidual_response {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hh : 0 < h) :
    (∫ w, poisson (Real.tanh h) 1 w ∂(angularResidual y)) =
      magnetization y h - spontaneousMag y := by
  simpa only [Circle.exp_zero, Complex.ofReal_zero, zero_mul, zero_div, add_zero,
    holMag_real hy hh, Complex.ofReal_re, M, ite_eq_right hy.1.ne'] using
      angularResidual_poisson (y := y) ⟨hy.1.le, hy.2⟩ hh 0

/-- The surface correction per site for the public periodic spin partition
function relative to the open cube at the same field. -/
theorem torus_pressure_surface (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    |finitePressure L K h -
      Real.log (Ising3D.partitionFn (box fun _ ↦ L) (fun _ ↦ K) h) / (L : ℝ) ^ 3| ≤
      3 * |K| / (L : ℝ) := by
  rw [ch_finitePressure_eq L hL]
  exact exAH_pr_pressure_sub_le L hL K h

/-- After subtracting `3K + h`, the bulk pressure coefficients are `u_j / j`.
The derivative of the full pressure is the real value of the holomorphic limit. -/
theorem bulk_activity_pressure {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hh : 0 < h) :
    HasSum (fun j : ℕ ↦ -aeval y (G (j + 1)) / ((j : ℝ) + 1) * Real.exp (-2 * h) ^ (j+1))
      (pressure3D y h - 3 * couplingOf y - h) ∧
    HasDerivAt (pressure3D y) (holMag y h).re h := by
  constructor
  · have hr : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hs : Summable (fun j : ℕ ↦ -aeval y (G (j + 1)) / ((j : ℝ) + 1) *
        Real.exp (-2 * h) ^ (j+1)) := by
      refine ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
        (Real.exp_pos _).le hr)).of_norm_bounded ?_
      intro j
      have hb := bulkCoeff_bound hy (j+1)
      rw [bulkCoeff, magCoeff, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, one_pow, mul_one] at hb
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by positivity :
        (0 : ℝ) < (j : ℝ) + 1), abs_of_pos (by positivity : 0 < Real.exp (-2*h) ^ (j+1))]
      refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have he := (pressure_uniqueness.1 y hy.1 hy.2).1.2.2 h hh
    have hv := Complex.hasSum_ofReal.mpr hs.hasSum
    rw [← Complex.hasSum_ofReal, ← he, fy]
    push_cast
    push_cast at hv
    exact hv.summable.hasSum
  · rw [holMag_real hy hh, Complex.ofReal_re, chP_aux_magnetization_eq y hy.1 hy.2,
      show pressure3D y = fun x ↦ pressure (fun _ ↦ p2F_K y) x from
        funext (ch_pressure3D_eq y hy.1 hy.2)]
    exact exAG_mag_hasDerivAt _ (p2F_K_nonneg y hy) h hh

end Magnetization

