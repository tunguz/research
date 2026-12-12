import Comparison

/- A bounded linear averaging operator on paths in the normalized
interval. The path parameter is separate from the terminal coordinate. -/
open Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSPaths

abbrev Path := C(↥(Icc (0:ℝ) 1), ℝ)

def Tracks (a : Path) (f : ℝ → ℝ) (x : ℝ) := ∀ s, a s = f (s.val*x)

local notation "I" => Icc (0:ℝ) 1

/-- The projection only defines the integrand outside the integration
interval. Its value in the interval is t*s. -/
def sample (s : I) (t : ℝ) : I := projIcc 0 1 zero_le_one (t*s.val)

theorem sample_val (s : I) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (sample s t).val = t*s.val := by
  rw [sample, projIcc_of_mem zero_le_one (unitInterval.mul_mem ht s.property)]

private theorem path_cont (a : Path) (s : I) : Continuous (fun t => a (sample s t)) :=
  a.continuous.comp (continuous_projIcc.comp (continuous_id.mul continuous_const))

private def mean (a : Path) : Path where
  toFun s := ∫ t : ℝ in (0:ℝ)..1, a (sample s t)
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (s : I) t => a (sample s t))
    exact a.continuous.comp (continuous_projIcc.comp
      (continuous_snd.mul (continuous_subtype_val.comp continuous_fst)))

private def meanLinear : Path →ₗ[ℝ] Path where
  toFun := mean
  map_add' := by
    intro a b
    ext s
    exact intervalIntegral.integral_add ((path_cont a s).intervalIntegrable 0 1)
      ((path_cont b s).intervalIntegrable 0 1)
  map_smul' := by
    intro c a
    ext s
    exact intervalIntegral.integral_const_mul c (fun t => a (sample s t))

private theorem mean_bound (a : Path) : ‖meanLinear a‖ ≤ 1 * ‖a‖ := by
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  change ‖∫ t : ℝ in (0:ℝ)..1, a (sample s t)‖ ≤ ‖a‖
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun t => a (sample s t)) (C := ‖a‖)
    (fun t _ => a.norm_coe_le_norm (sample s t))

def avg : Path →L[ℝ] Path := meanLinear.mkContinuous 1 mean_bound

theorem avg_apply (a : Path) (s : I) :
    avg a s = ∫ t : ℝ in (0:ℝ)..1, a (sample s t) := rfl

theorem norm_avg : ‖avg‖ ≤ 1 := avg.opNorm_le_bound zero_le_one mean_bound

theorem avg_const (y : ℝ) :
    avg (ContinuousMap.const _ y) = ContinuousMap.const _ y := by
  ext s
  simp [avg_apply, intervalIntegral.integral_const]

@[simp] theorem avg_at_zero (a : Path) : avg a 0 = a 0 := by
  have e (t : ℝ) : sample 0 t = 0 := by
    simp [sample]
  simp [avg_apply,e,intervalIntegral.integral_const]

theorem avg_zero (a : Path) (s : I) (h : s.val = 0) : avg a s = a s := by
  have e : s = 0 := Subtype.ext h
  rw [e, avg_at_zero]

open Classical in
def path (f : ℝ → ℝ) (x : ℝ) : Path :=
  if h : Continuous (fun s : I => f (s.val*x)) then ⟨_,h⟩ else 0

theorem near {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), p x) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, p (s*x) := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds (0:ℝ) he] with x hx
  intro s hs
  apply sub
  rw [mem_ball_zero_iff, norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.mp hx)

theorem tracks {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), Tracks (path f x) f x := by
  filter_upwards [near h.eventually_analyticAt] with x hx
  have c : Continuous (fun s : I => f (s.val*x)) := by
    rw [continuous_iff_continuousAt]
    exact fun s => (hx _ s.property).continuousAt.comp
      (f := fun t : I => t.val*x) (by fun_prop)
  intro s
  simp [path,c]

/-- Uniform convergence of the rescaled paths to the initial value. -/
theorem scales {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    Tendsto (path f) (𝓝 0) (𝓝 (ContinuousMap.const _ (f 0))) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have small : ∀ᶠ x in 𝓝 (0:ℝ), dist (f x) (f 0) < ε/2 :=
    h.continuousAt.tendsto (ball_mem_nhds _ (half_pos he))
  filter_upwards [tracks h, near small] with x hx hs
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [ContinuousMap.norm_le _ (half_pos he).le]
  intro s
  change ‖path f x s - f 0‖ ≤ ε/2
  rw [hx s, ← dist_eq_norm_sub]
  exact (hs _ s.property).le

theorem primitive {a b : Path} {f g : ℝ → ℝ} {x : ℝ}
    (ha : Tracks a f x) (hb : Tracks b g x)
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt f (g (s*x)) (s*x)) (s : I) :
    a s = f 0 + s.val*x*(avg b s) := by
  have h : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun u : ℝ => f (u*s.val*x)) (b (sample s t) * (s.val*x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have du := ((hasDerivAt_id' t).mul_const s.val).mul_const x
    rw [hb, sample_val s ht]
    simpa only [one_mul, Function.comp_def] using
      (d _ (unitInterval.mul_mem ht s.property)).comp t du
  have ci : Continuous (fun t => b (sample s t) * (s.val*x)) :=
    (path_cont b s).mul continuous_const
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt h (ci.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul,zero_mul] at eq
  rw [ha, avg_apply]
  linarith

#print axioms sample_val
#print axioms avg_apply
#print axioms norm_avg
#print axioms avg_const
#print axioms avg_at_zero
#print axioms avg_zero
#print axioms near
#print axioms tracks
#print axioms scales
#print axioms primitive
end PC3461.AdSPaths
end
