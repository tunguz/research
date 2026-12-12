import PolarBasis

/- Smooth radial division, over the reals. A divided difference at
the origin is the integral of the derivative on a line segment.
Differentiation with respect to the endpoint inserts a factor t. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Polar
variable {R x t : ℝ} {f : ℝ → ℝ}

abbrev ball (R : ℝ) := Ioo (-R) R

theorem scale_mem (hx : x ∈ ball R) (ht : t ∈ Icc (0:ℝ) 1) : t*x ∈ ball R := by
  rw [show ball R = Ioo (-R) R from rfl,mem_Ioo,← abs_lt,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.mpr hx)

theorem deriv_smooth (hf : ContDiffOn ℝ ∞ f (ball R)) :
    ContDiffOn ℝ ∞ (deriv f) (ball R) :=
  hf.deriv_of_isOpen isOpen_Ioo (by simp)

theorem diff (hf : ContDiffOn ℝ ∞ f (ball R)) (hx : x ∈ ball R) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by simp) _ hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt

def mean (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := ∫ t in (0:ℝ)..1, f (t*x)*t^n

theorem integrable (hf : ContinuousOn f (ball R)) (hx : x ∈ ball R) (n : ℕ) :
    IntervalIntegrable (fun t => f (t*x)*t^n) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (hf.comp (by fun_prop : ContinuousOn (fun t => t*x) (Icc (0:ℝ) 1))
    (fun _ ht => scale_mem hx ht)).mul (by fun_prop)

theorem dmean (hf : ContDiffOn ℝ ∞ f (ball R)) (n : ℕ) (hx : x ∈ ball R) :
    HasDerivAt (mean f n) (mean (deriv f) (n+1) x) x := by
  obtain ⟨a,ha,ha'⟩ := exists_between (abs_lt.mpr (show -R < x ∧ x < R from hx))
  have sub : ball a ⊆ ball R := Ioo_subset_Ioo (neg_le_neg ha'.le) ha'.le
  have sub' : Icc (-a) a ⊆ ball R := Icc_subset_Ioo (neg_lt_neg ha') ha'
  have h := (deriv_smooth hf).continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (h.mono sub')
  have u : ball a ∈ 𝓝 x := isOpen_Ioo.mem_nhds (abs_lt.mp ha)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z t => f (t*z)*t^n) (F':=fun z t => deriv f (t*z)*t^(n+1))
    (bound:=fun _ => C) u ?_ (integrable hf.continuousOn hx n)
    (intervalIntegrable_iff.mp (integrable h hx (n+1))).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [u] with z hz
    exact (intervalIntegrable_iff.mp (integrable hf.continuousOn (sub hz) n)).aestronglyMeasurable
  · filter_upwards with t
    rw [uIoc_of_le zero_le_one]
    intro ht z hz
    rw [norm_mul,norm_pow,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
      (hC _ (Ioo_subset_Icc_self (scale_mem hz (Ioc_subset_Icc_self ht))))
  filter_upwards with t
  rw [uIoc_of_le zero_le_one]
  intro ht z hz
  have k := diff hf (scale_mem (sub hz) (Ioc_subset_Icc_self ht))
  apply ((k.comp z ((hasDerivAt_id' z).const_mul t)).mul_const (t^n)).congr_deriv
  ring

theorem mean_smooth (hf : ContDiffOn ℝ ∞ f (ball R)) (n : ℕ) :
    ContDiffOn ℝ ∞ (mean f n) (ball R) := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing f n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (dmean hf n hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun _ hx => (dmean hf n hx).differentiableAt.differentiableWithinAt,
      by simp,(ih (deriv_smooth hf) (n+1)).congr (fun _ hx => (dmean hf n hx).deriv)⟩

theorem slope_eq (hf : ContDiffOn ℝ ∞ f (ball R)) :
    EqOn (dslope f 0) (mean (deriv f) 0) (ball R) := by
  intro x hx
  by_cases e : x = 0
  · simp [e,mean]
  have hi : IntervalIntegrable (fun t => deriv f (t*x)*x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact ((deriv_smooth hf).continuousOn.comp
      (by fun_prop : ContinuousOn (fun t => t*x) (Icc (0:ℝ) 1))
      (fun _ ht => scale_mem hx ht)).mul continuousOn_const
  have step (t) (ht : t ∈ uIcc 0 1) : HasDerivAt (fun t => f (t*x)) (deriv f (t*x)*x) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simpa using! (diff hf (scale_mem hx ht)).comp t ((hasDerivAt_id' t).mul_const x)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt step hi
  rw [intervalIntegral.integral_mul_const,one_mul,zero_mul] at eq
  have ec := sub_smul_dslope f 0 x
  simp only [sub_zero,smul_eq_mul] at ec
  simp only [mean,pow_zero,mul_one]
  exact mul_left_cancel₀ e (ec.trans (by rw [mul_comm,eq]))

theorem slope_smooth (hf : ContDiffOn ℝ ∞ f (ball R)) :
    ContDiffOn ℝ ∞ (dslope f 0) (ball R) :=
  (mean_smooth (deriv_smooth hf) 0).congr (slope_eq hf)

#print axioms dmean
#print axioms mean_smooth
#print axioms slope_smooth
end PC3461.Polar
end
