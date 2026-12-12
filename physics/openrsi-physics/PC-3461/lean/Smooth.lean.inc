/- Regularizing the integral quotient at both axes. The only derivatives
   used at the ends are derivatives within the closed interval. -/
namespace FP
section
open MeasureTheory Filter Topology

local notation "J" => Icc (-1 : ℝ) 1
local notation "U" => Ioo (-1 : ℝ) 1

/-- Upgrade interior derivative data without assuming smooth extensions. -/
theorem smooth_of_deriv {n : ℕ} {g f : ℝ → ℝ} (hg : ContinuousOn g J)
    (hf : ContDiffOn ℝ n f J) (hd : ∀ x ∈ U, HasDerivAt g (f x) x) :
    ContDiffOn ℝ (n+1 : ℕ) g J := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
  have h₀ : (-1 : ℝ) ∈ J := by norm_num
  have hw (x : ℝ) (hx : x ∈ J) : HasDerivWithinAt g (f x) J x := by
    have : Fact (x ∈ J) := ⟨hx⟩
    have hc := hf.continuousOn
    have hprim : HasDerivWithinAt (fun t => ∫ y in (-1 : ℝ)..t, f y) (f x) J x :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hc.mono (uIcc_subset_Icc h₀ hx)).intervalIntegrable
        (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)
    refine (hprim.const_add (g (-1))).congr_of_mem ?_ hx
    intro y hy
    have hsub : Icc (-1 : ℝ) y ⊆ J := Icc_subset_Icc le_rfl hy.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hg.mono hsub)
      (fun z hz => hd z ⟨hz.1, hz.2.trans_le hy.2⟩)
      (hc.mono (uIcc_subset_Icc h₀ hy)).intervalIntegrable]
    ring
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hu]
  exact ⟨fun x hx => (hw x hx).differentiableWithinAt, by simp,
    hf.congr fun x hx => (hw x hx).derivWithin (hu x hx)⟩

namespace Regularize

/-- Weighted average along the segment starting at e. -/
def avg (e : ℝ) (r : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s^r * f (e + (x-e)*s)

variable {f Q : ℝ → ℝ} {e x : ℝ}

theorem seg (he : e ∈ J) (hx : x ∈ J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    e + (x-e)*s ∈ J := by
  have hm := (convex_Icc (-1 : ℝ) 1) he hx (sub_nonneg.mpr hs.2) hs.1 (by ring)
  rw [smul_eq_mul, smul_eq_mul, show (1-s)*e+s*x = e + (x-e)*s by ring] at hm
  exact hm

theorem seg_open (he : e ∈ J) (hx : x ∈ U) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    e + (x-e)*s ∈ U := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr he.1),
      mul_pos hs.1 (sub_pos.mpr hx.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr he.2),
      mul_pos hs.1 (sub_pos.mpr hx.2)]

theorem avg_cont (he : e ∈ J) (r : ℕ) (hf : ContinuousOn f J) :
    ContinuousOn (avg e r f) J := by
  let g := fun y : ℝ => f (max (-1) (min 1 y))
  have hg : Continuous g := hf.comp_continuous (by fun_prop) (by
    intro y
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hg' : Continuous (avg e r g) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s => s^r * g (e+(x-e)*s))
    unfold Function.uncurry
    fun_prop
  apply hg'.continuousOn.congr
  intro y hy
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hm := seg he hy hs
  simp only [g, min_eq_right hm.2, max_eq_right hm.1]

private theorem int_avg (he : e ∈ J) (hx : x ∈ J) (r : ℕ) (hf : ContinuousOn f J) :
    IntervalIntegrable (fun s => s^r * f (e+(x-e)*s)) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (continuousOn_id.pow r).mul (hf.comp (by fun_prop) (fun _ hs => seg he hx hs))

/-- Differentiate under the integral. On the open orbit interval and
0 < s ≤ 1 the sample points always lie in the open interval. -/
theorem avg_deriv (he : e ∈ J) (hx : x ∈ U) (r : ℕ) {d : ℝ → ℝ}
    (hf : ContinuousOn f J) (hd : ContinuousOn d J)
    (hfd : ∀ y ∈ U, HasDerivAt f (d y) y) :
    HasDerivAt (avg e r f) (avg e (r+1) d x) x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => s^r * f (e + (y-e)*s))
    (F' := fun y s => s^(r+1) * d (e+(y-e)*s))
    (bound := fun _ => M) (μ := volume) (a := 0) (b := 1)
    (isOpen_Ioo.mem_nhds hx) ?_ (int_avg he (Ioo_subset_Icc_self hx) r hf)
    ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (intervalIntegrable_iff.mp (int_avg he (Ioo_subset_Icc_self hy) r hf)).aestronglyMeasurable
  · exact (intervalIntegrable_iff.mp
      (int_avg he (Ioo_subset_Icc_self hx) (r+1) hd)).aestronglyMeasurable
  · filter_upwards with s hs y hy
    rw [uIoc_of_le zero_le_one] at hs
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1.le hs.2)).trans
      (hM _ (Ioo_subset_Icc_self (seg_open he hy hs)))
  · filter_upwards with s hs y hy
    rw [uIoc_of_le zero_le_one] at hs
    have hc := (((hasDerivAt_id' y).sub_const e).mul_const s).const_add e
    refine (((hfd _ (seg_open he hy hs)).comp y hc).const_mul (s^r)).congr_deriv ?_
    rw [pow_succ]
    ring

theorem avg_smooth {n : ℕ} (he : e ∈ J) (r : ℕ) (hf : ContDiffOn ℝ n f J) :
    ContDiffOn ℝ n (avg e r f) J := by
  induction n generalizing r f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact avg_cont he r hf.continuousOn
  | succ n ih =>
    have hu : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu] at hf
    refine smooth_of_deriv (avg_cont he r hf.1.continuousOn) (ih (r+1) hf.2.2) ?_
    intro x hx
    apply avg_deriv he hx r hf.1.continuousOn hf.2.2.continuousOn
    exact fun y hy => (hf.1 y (Ioo_subset_Icc_self hy)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)

private theorem change_variable (e x : ℝ) (g : ℝ → ℝ) :
    (∫ y in e..x, g y) =
      (x-e) * ∫ s in (0 : ℝ)..1, g (e + (x-e)*s) := by
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]
  simp

/-- Quotient of Q by x−e, with the within-interval derivative at e. -/
def slopeQ (Q : ℝ → ℝ) (e : ℝ) := avg e 0 (derivWithin Q J)

theorem slopeQ_self (Q : ℝ → ℝ) (e : ℝ) :
    slopeQ Q e e = derivWithin Q J e := by
  simp [slopeQ, avg]

theorem slopeQ_factor {n : ℕ} (he : e ∈ J) (hQ : ContDiffOn ℝ (n+1 : ℕ) Q J)
    (hz : Q e = 0) (hx : x ∈ J) :
    Q x = (x-e) * slopeQ Q e x := by
  have h₁ := hQ.continuousOn
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))] at hQ
  have hsub := uIcc_subset_Icc he hx
  have hf : (∫ y in e..x, derivWithin Q J y) = Q x - Q e := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (h₁.mono hsub) _
      (hQ.2.2.continuousOn.mono hsub).intervalIntegrable
    intro y hy
    have hy' : y ∈ U := ⟨(le_min he.1 hx.1).trans_lt hy.1, hy.2.trans_le (max_le he.2 hx.2)⟩
    exact ((hQ.1 y (Ioo_subset_Icc_self hy')).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hy'.1 hy'.2)).hasDerivWithinAt
  rw [hz, sub_zero, change_variable] at hf
  simpa only [slopeQ, avg, pow_zero, one_mul] using hf.symm

/-- The cubic power in the integral contributes three factors of x−e.
The fourth factor comes from the change of variable. -/
def numerator (Q f : ℝ → ℝ) (e : ℝ) := avg e 3 (fun y => slopeQ Q e y ^ 3 * f y)

theorem numerator_factor {n : ℕ} (he : e ∈ J) (hQ : ContDiffOn ℝ (n+1 : ℕ) Q J)
    (hz : Q e = 0) (hx : x ∈ J) (f : ℝ → ℝ) :
    (∫ y in e..x, Q y ^ 3 * f y) = (x-e)^4 * numerator Q f e x := by
  rw [change_variable, show (x-e)^4 = (x-e) * (x-e)^3 by ring, mul_assoc]
  apply congrArg (fun b : ℝ => (x-e) * b)
  unfold numerator avg
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  dsimp only
  rw [slopeQ_factor he hQ hz (seg he hx hs)]
  ring

theorem numerator_eq {n : ℕ} (he : e ∈ J) (hQ : ContDiffOn ℝ (n+1 : ℕ) Q J)
    (hz : Q e = 0) (hx : x ∈ J) (f : ℝ → ℝ) :
    Q x ^ 4 * numerator Q f e x =
      slopeQ Q e x ^ 4 * ∫ y in e..x, Q y ^ 3 * f y := by
  rw [numerator_factor he hQ hz hx, slopeQ_factor he hQ hz hx]
  ring

end Regularize

open Regularize

/-- A single smooth quotient, combining both endpoint expansions. Although
each slope can vanish at the opposite end, they never vanish together.
The zero total integral is exactly the compatibility condition. -/
theorem regT {n : ℕ} {f Q : ℝ → ℝ} (hf : ContDiffOn ℝ n f J)
    (hq : ContDiffOn ℝ (n+1 : ℕ) Q J) (qa : Q (-1) = 0) (qb : Q 1 = 0)
    (pa : 0 < derivWithin Q J (-1)) (pb : derivWithin Q J 1 < 0)
    (pq : ∀ x ∈ U, 0 < Q x)
    (hzero : (∫ y in (-1 : ℝ)..1, Q y ^ 3 * f y) = 0) :
    ∃ T : ℝ → ℝ, ContDiffOn ℝ n T J ∧
      ∀ x ∈ U, Q x ^ 4 * T x = ∫ y in (-1 : ℝ)..x, Q y ^ 3 * f y := by
  have ha : (-1 : ℝ) ∈ J := by norm_num
  have hb : (1 : ℝ) ∈ J := by norm_num
  have hd : ContDiffOn ℝ n (derivWithin Q J) J := by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1))] at hq
    exact hq.2.2
  have hs (e : ℝ) (he : e ∈ J) : ContDiffOn ℝ n (slopeQ Q e) J := avg_smooth he 0 hd
  have hn (e : ℝ) (he : e ∈ J) : ContDiffOn ℝ n (numerator Q f e) J :=
    avg_smooth he 3 (((hs e he).pow 3).mul hf)
  have hp (x : ℝ) (hx : x ∈ J) :
      slopeQ Q (-1) x ^ 4 + slopeQ Q 1 x ^ 4 ≠ 0 := by
    rcases hx.1.eq_or_lt with h|h
    · subst x
      rw [slopeQ_self]
      positivity
    rcases hx.2.eq_or_lt with k|k
    · subst x
      rw [slopeQ_self]
      have hne := pb.ne
      positivity
    have hne : slopeQ Q (-1) x ≠ 0 := by
      intro hz
      have hh := slopeQ_factor ha hq qa hx
      rw [hz, mul_zero] at hh
      exact (pq x ⟨h,k⟩).ne' hh
    positivity
  refine ⟨fun x => (numerator Q f (-1) x + numerator Q f 1 x) /
    (slopeQ Q (-1) x ^ 4 + slopeQ Q 1 x ^ 4),
    ((hn _ ha).add (hn _ hb)).div (((hs _ ha).pow 4).add ((hs _ hb).pow 4)) hp, ?_⟩
  intro x hx
  have hxc := Ioo_subset_Icc_self hx
  have hc : ContinuousOn (fun y => Q y ^ 3 * f y) J :=
    (hq.continuousOn.pow 3).mul hf.continuousOn
  have hi : (∫ y in (1 : ℝ)..x, Q y ^ 3 * f y) =
      ∫ y in (-1 : ℝ)..x, Q y ^ 3 * f y := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      (hc.mono (uIcc_subset_Icc hb hxc)).intervalIntegrable
    rwa [hzero, zero_add] at h
  rw [← mul_div_assoc, div_eq_iff (hp x hxc), mul_add,
    numerator_eq ha hq qa hxc, numerator_eq hb hq qb hxc, hi]
  ring

#print axioms regT

/-- By uniqueness on the open interval and continuity, the quotient already
constructed at order zero is the same at every higher derivative order. -/
theorem regT_smooth {n : ℕ} {f Q T : ℝ → ℝ} (hf : ContDiffOn ℝ n f J)
    (hq : ContDiffOn ℝ (n+1 : ℕ) Q J) (qa : Q (-1) = 0) (qb : Q 1 = 0)
    (pa : 0 < derivWithin Q J (-1)) (pb : derivWithin Q J 1 < 0)
    (pq : ∀ x ∈ U, 0 < Q x)
    (hzero : (∫ y in (-1 : ℝ)..1, Q y ^ 3 * f y) = 0)
    (hcont : ContinuousOn T J)
    (ht : ∀ x ∈ U, Q x ^ 4 * T x = ∫ y in (-1 : ℝ)..x, Q y ^ 3 * f y) :
    ContDiffOn ℝ n T J := by
  obtain ⟨S, hs, he⟩ := regT hf hq qa qb pa pb pq hzero
  have heq : EqOn T S U := by
    intro y hy
    exact mul_left_cancel₀ (pow_ne_zero 4 (pq y hy).ne') ((ht y hy).trans (he y hy).symm)
  have hsub : J ⊆ closure U := by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact hs.congr fun _ hx => heq.of_subset_closure hcont hs.continuousOn Ioo_subset_Icc_self hsub hx

end
end FP
