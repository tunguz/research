/- The Dirichlet solver and regularity of the polynomial integration
kernels on the entire closed interval, with one-sided endpoint derivatives. -/
namespace FP

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

private theorem closed_ftc {f : ℝ → ℝ} (hf : ContinuousOn f I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (fun z => ∫ y in (0 : ℝ)..z, f y) (f x) I x := by
  have : Fact (x ∈ I) := ⟨hx⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf x hx)
  exact (hf.mono (uIcc_subset_Icc (show (0:ℝ) ∈ I by norm_num) hx)).intervalIntegrable

private theorem smooth_successor {n : ℕ} {f df : ℝ → ℝ} (hf : ContDiffOn ℝ n df I)
    (h : ∀ x ∈ I, HasDerivWithinAt f (df x) I x) : ContDiffOn ℝ (n+1) f I := by
  have hu := uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1)
  rw [contDiffOn_succ_iff_derivWithin hu]
  exact ⟨fun x hx => (h x hx).differentiableWithinAt, by simp,
    hf.congr (fun x hx => (h x hx).derivWithin (hu x hx))⟩

theorem primitive_smooth {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ (n+1) (fun x => ∫ y in (0 : ℝ)..x, g y) I :=
  smooth_successor hg (closed_ftc hg.continuousOn)

private def firstMoment (f : ℝ → ℝ) (x : ℝ) := ∫ y in (0 : ℝ)..x, (x-y)*f y

private theorem firstMoment_diff {f : ℝ → ℝ} (hf : ContinuousOn f I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (firstMoment f) (∫ y in (0 : ℝ)..x, f y) I x := by
  have hm := (((hasDerivAt_id' x).hasDerivWithinAt.mul (closed_ftc hf x hx))).sub
    (closed_ftc (continuousOn_id.mul hf) x hx)
  refine (hm.congr_deriv ?_).congr_of_mem ?_ hx
  · simp
  · intro z hz
    have hf' := hf.mono (uIcc_subset_Icc (show (0:ℝ) ∈ I by norm_num) hz)
    change (∫ y in (0 : ℝ)..z, (z-y)*f y) =
      z * (∫ y in (0 : ℝ)..z, f y) - ∫ y in (0 : ℝ)..z, y*f y
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun y => z * f y) (g := fun y => y * f y)
      (continuousOn_const.mul hf').intervalIntegrable
      (continuousOn_id.mul hf').intervalIntegrable, intervalIntegral.integral_const_mul]

private theorem firstMoment_smooth {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ (n+1+1) (firstMoment f) I := by
  have h : ContDiffOn ℝ ((↑(n + 1 : ℕ) : ℕ∞ω) + 1) (firstMoment f) I :=
    smooth_successor (n := n+1) (by simpa using primitive_smooth hf : ContDiffOn ℝ (↑(n+1:ℕ))
      (fun x => ∫ y in (0 : ℝ)..x, f y) I) (firstMoment_diff hf.continuousOn)
  simpa using h

theorem quadratic_smooth {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ (n+1) (fun x => ∫ y in (0 : ℝ)..x, (x-y)^2*g y) I := by
  have hm := firstMoment_smooth hg
  have hn := firstMoment_smooth (contDiffOn_id.mul hg)
  have hh := (contDiffOn_id.mul hm).sub hn
  apply (hh.of_le (le_add_of_nonneg_right (by simp : (0 : ℕ∞ω) ≤ 1))).congr
  intro z hz
  have hf' := hg.continuousOn.mono (uIcc_subset_Icc (show (0:ℝ) ∈ I by norm_num) hz)
  have hker : ContinuousOn (fun y => z - y) (uIcc 0 z) :=
    continuousOn_const.sub continuousOn_id
  change _ = z * (∫ y in (0:ℝ)..z, (z-y)*g y) - ∫ y in (0:ℝ)..z, (z-y)*(y*g y)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (f := fun y => z * ((z - y) * g y)) (g := fun y => (z - y) * (y * g y))
    (continuousOn_const.mul (hker.mul hf')).intervalIntegrable
    (hker.mul (continuousOn_id.mul hf')).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro y _
  ring

private def solveForce (g : ℝ → ℝ) (x : ℝ) := -2 + 6 * (3/14 + g x / 10000)
private def origin (g : ℝ → ℝ) :=
  -(firstMoment (solveForce g) (-1) + firstMoment (solveForce g) 1)/2
private def tilt (g : ℝ → ℝ) :=
  (firstMoment (solveForce g) (-1) - firstMoment (solveForce g) 1)/2

/-- Integrate Q″ twice from the center, then correct both endpoint values
with the unique affine function imposing homogeneous Dirichlet conditions. -/
def solv (g : ℝ → ℝ) (x : ℝ) := origin g + tilt g * x + firstMoment (solveForce g) x

theorem solv_left (g : ℝ → ℝ) : solv g (-1) = 0 := by
  unfold solv origin tilt
  ring

theorem solv_right (g : ℝ → ℝ) : solv g 1 = 0 := by
  unfold solv origin tilt
  ring

theorem solv_qIntegral (g : ℝ → ℝ) :
    ∃ a b : ℝ, ∀ x ∈ J, solv g x = a + b * x +
      ∫ y in (0 : ℝ)..x, (x-y) * (-2 + 6 * (3/14 + g y/10000)) :=
  ⟨origin g, tilt g, fun _ _ => rfl⟩

theorem solv_zero (x : ℝ) : solv 0 x = 5/14 * (1-x^2) := by
  have h (z : ℝ) : firstMoment (solveForce 0) z = -5/14*z^2 := by
    unfold firstMoment solveForce
    simp only [Pi.zero_apply, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub (f := fun _ => z) (g := fun y => y)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    simp
    ring
  unfold solv origin tilt
  rw [h, h, h]
  ring

theorem solv_smooth₂ {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ (n+1+1) (solv g) I := by
  have hf : ContDiffOn ℝ n (solveForce g) I := by unfold solveForce; fun_prop
  exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).add (firstMoment_smooth hf)

theorem solv_smooth {n : ℕ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g I) :
    ContDiffOn ℝ (n+1) (solv g) I :=
  (solv_smooth₂ hg).of_le (le_add_of_nonneg_right (by simp))

theorem solv_cont {g : ℝ → ℝ} (hg : ContinuousOn g I) : ContinuousOn (solv g) I :=
  (solv_smooth (n := 0) (by simpa using hg : ContDiffOn ℝ (↑(0:ℕ)) g I)).continuousOn

private def velocity (g : ℝ → ℝ) (x : ℝ) := tilt g + ∫ y in (0 : ℝ)..x, solveForce g y

private theorem solv_d {g : ℝ → ℝ} (hg : ContinuousOn g I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (solv g) (velocity g x) I x := by
  have hf : ContinuousOn (solveForce g) I := by unfold solveForce; fun_prop
  refine ((((hasDerivAt_id' x).const_mul (tilt g)).const_add (origin g)).hasDerivWithinAt.add
    (firstMoment_diff hf x hx)).congr_deriv ?_
  simp [velocity]

theorem solv_deriv_eq {g : ℝ → ℝ} (hg : ContinuousOn g I) (x : ℝ) (hx : x ∈ J) :
    deriv (solv g) x = derivWithin (solv g) I x := by
  have hv := solv_d hg x (Ioo_subset_Icc_self hx)
  rw [(hv.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv,
    hv.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x (Ioo_subset_Icc_self hx))]

private theorem velocity_d {g : ℝ → ℝ} (hg : ContinuousOn g I) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (velocity g) (solveForce g x) I x := by
  have hf : ContinuousOn (solveForce g) I := by unfold solveForce; fun_prop
  exact (closed_ftc hf x hx).const_add (tilt g)

private def envelope (g g' : ℝ → ℝ) (s d x : ℝ) :=
  s*(solv g x - solv g' x) - 0.0003*d*(1-x^2)

private theorem envelope_d {g g' : ℝ → ℝ} (hg : ContinuousOn g I) (hg' : ContinuousOn g' I)
    (s d x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (envelope g g' s d)
      (s*(velocity g x - velocity g' x) + 0.0006*d*x) I x := by
  refine ((((solv_d hg x hx).sub (solv_d hg' x hx)).const_mul s).sub
    ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (0.0003*d)).hasDerivWithinAt).congr_deriv ?_
  norm_num
  ring

private theorem envelope_convex {g g' : ℝ → ℝ} {d : ℝ}
    (hg : ContinuousOn g I) (hg' : ContinuousOn g' I)
    (hd : ∀ y ∈ I, |g y - g' y| ≤ d) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ConvexOn ℝ I (envelope g g' s d) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun x => s*(velocity g x - velocity g' x) + 0.0006*d*x)
    (f'' := fun x => s*(solveForce g x - solveForce g' x) + 0.0006*d)
  · exact fun x hx => (envelope_d hg hg' s d x hx).continuousWithinAt
  · exact fun x hx => (envelope_d hg hg' s d x (interior_subset hx)).mono interior_subset
  · intro x hx
    have hm := ((velocity_d hg x (interior_subset hx)).sub
      (velocity_d hg' x (interior_subset hx))).const_mul s
    refine ((hm.add ((hasDerivAt_id' x).const_mul
      (0.0006*d)).hasDerivWithinAt).mono interior_subset).congr_deriv ?_
    ring
  · intro x hx
    have he := abs_le.mp (hd x (interior_subset hx))
    unfold solveForce
    rcases hs with rfl | rfl <;> linarith

/-- Sharp sup-norm comparison for the inverse Dirichlet Laplacian.
For the derivative use a supporting line at x and both parabolic barriers.
At the right endpoint reverse the sign and use the full interval. -/
theorem solv_diff {g g' : ℝ → ℝ} {d : ℝ}
    (hg : ContinuousOn g I) (hg' : ContinuousOn g' I)
    (hd : ∀ y ∈ I, |g y - g' y| ≤ d) (x : ℝ) (hx : x ∈ I) :
    |solv g x - solv g' x| ≤ 0.0003 * (1-x^2) * d ∧
    |derivWithin (solv g) I x - derivWithin (solv g') I x| ≤ 0.0006*d := by
  have hl : (-1 : ℝ) ∈ I := by norm_num
  have hr : (1 : ℝ) ∈ I := by norm_num
  have z₁ (s : ℝ) : envelope g g' s d (-1) = 0 := by simp [envelope, solv_left]
  have z₂ (s : ℝ) : envelope g g' s d 1 = 0 := by simp [envelope, solv_right]
  have le (s : ℝ) (hs : s = 1 ∨ s = -1) : envelope g g' s d x ≤ 0 := by
    have hc := (envelope_convex hg hg' hd s hs).2 hl hr
      (show 0 ≤ (1-x)/2 by linarith [hx.2]) (show 0 ≤ (1+x)/2 by linarith [hx.1])
      (by ring)
    rw [smul_eq_mul, smul_eq_mul, show (1-x)/2*(-1)+(1+x)/2*1 = x by ring,
      z₁, z₂, smul_zero, smul_zero, add_zero] at hc
    exact hc
  have de (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s*(velocity g x - velocity g' x) ≤ 0.0006*d := by
    have hn : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    rcases hx.2.lt_or_eq with hlt | heq
    · have hslope := (envelope_convex hg hg' hd s hs).le_slope_of_hasDerivWithinAt hx hr hlt
        (envelope_d hg hg' s d x hx)
      rw [slope_def_field, z₂, le_div_iff₀ (sub_pos.mpr hlt)] at hslope
      have hneg := le (-s) hn
      apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
      unfold envelope at hslope hneg
      linarith
    · subst x
      have hslope := (envelope_convex hg hg' hd (-s) hn).slope_le_of_hasDerivWithinAt hl hr
        (by norm_num) (envelope_d hg hg' (-s) d 1 hr)
      rw [slope_def_field, z₁, z₂, sub_zero, zero_div] at hslope
      linarith
  constructor
  · have lp := le 1 (Or.inl rfl)
    have lm := le (-1) (Or.inr rfl)
    unfold envelope at lp lm
    rw [abs_le]
    constructor <;> linarith
  · have hu := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx
    rw [(solv_d hg x hx).derivWithin hu, (solv_d hg' x hx).derivWithin hu, abs_le]
    constructor <;> linarith [de 1 (Or.inl rfl), de (-1) (Or.inr rfl)]

theorem solv_zero_deriv (x : ℝ) (hx : x ∈ I) : derivWithin (solv 0) I x = -5/7*x := by
  rw [show solv 0 = (fun z => 5/14*(1-z^2)) from funext solv_zero]
  have h : HasDerivAt (fun z => 5/14*(1-z^2)) (-5/7*x) x := by
    refine ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (5/14)).congr_deriv ?_
    norm_num
    ring
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1) x hx)

theorem solv_bounds {g : ℝ → ℝ} (hg : ContinuousOn g I) (h : ∀ x ∈ I, |g x| ≤ 1)
    (x : ℝ) (hx : x ∈ I) :
    |solv g x - 5/14*(1-x^2)| ≤ 0.0003*(1-x^2) ∧
    |derivWithin (solv g) I x + 5/7*x| ≤ 0.0006 := by
  have he := solv_diff (d := 1) (g' := 0) hg continuousOn_const
    (fun y hy => by simpa using h y hy) x hx
  simpa only [solv_zero, solv_zero_deriv x hx, neg_div, neg_mul, sub_neg_eq_add, mul_one] using he

#print axioms solv_smooth₂
#print axioms solv_diff
#print axioms quadratic_smooth
end FP
