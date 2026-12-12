import NegativeSystem

open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false

namespace PC3461.NegativeEstimates
open Negative PositiveReduction

/-- Mean value estimate allowing derivatives that are specified only
on the open interval and may be undefined at its endpoints. -/
theorem slope_bound {a t M : ℝ} {f : ℝ → ℝ} (h : a < t)
    (hc : ContinuousOn f (Icc a t))
    (hd : ∀ x ∈ Ioo a t, ∃ v : ℝ, HasDerivAt f v x ∧ |v| ≤ M) :
    |f t - f a| ≤ M*(t-a) := by
  have df : DifferentiableOn ℝ f (Ioo a t) := by
    intro x hx
    obtain ⟨v, hv, _⟩ := hd x hx
    exact hv.differentiableAt.differentiableWithinAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f h hc df
  obtain ⟨v, hv, hm⟩ := hd x hx
  rw [← hv.deriv, he, abs_div, abs_of_pos (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)] at hm
  exact hm

/-- Identical left slopes and the acceleration equations control the
difference of Q and q by the warp error, with a factor vanishing at the axis.
Each derivative at the axis is taken within its own closed interval. -/
theorem delta {Λ c K a b d t : ℝ} {G P Q g p q : ℝ → ℝ}
    (h : System Λ c K a b G P Q) (h' : System Λ c K a d g p q)
    (hs : derivWithin Q (Icc a b) a = derivWithin q (Icc a d) a)
    (ht : t ∈ Ioo a b) (ht' : t ∈ Ioo a d)
    (M : ℝ) (hm : 0 ≤ M) (hM : ∀ x ∈ Icc a t, |G x-g x| ≤ M) :
    |Q t - q t| ≤ (6 * |Λ| * (b-a))*M*(t-a) := by
  let F := fun x => derivWithin Q (Icc a b) x - derivWithin q (Icc a d) x
  have fc : ContinuousOn F (Icc a t) := by
    have cQ := (h.cq.derivWithin (uniqueDiffOn_Icc h.ordered) (m := ∞) (by simp)).continuousOn
    have cq := (h'.cq.derivWithin (uniqueDiffOn_Icc h'.ordered) (m := ∞) (by simp)).continuousOn
    exact (cQ.mono (Icc_subset_Icc le_rfl ht.2.le)).sub (cq.mono (Icc_subset_Icc le_rfl ht'.2.le))
  have fd (y : ℝ) (hy : y ∈ Ioo a t) :
      ∃ v : ℝ, HasDerivAt F v y ∧ |v| ≤ 6 * |Λ| * M := by
    have hyb : y ∈ Ioo a b := ⟨hy.1, hy.2.trans ht.2⟩
    have hyd : y ∈ Ioo a d := ⟨hy.1, hy.2.trans ht'.2⟩
    refine ⟨-(6*Λ)*(G y-g y), ?_, ?_⟩
    · refine (((h.acc y hyb).fun_sub (h'.acc y hyd)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hyb, isOpen_Ioo.mem_nhds hyd] with z hzb hzd
      simp only [F, derivWithin_of_mem_nhds (Icc_mem_nhds hzb.1 hzb.2),
        derivWithin_of_mem_nhds (Icc_mem_nhds hzd.1 hzd.2)]
    · rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      exact mul_le_mul_of_nonneg_left (hM y (Ioo_subset_Icc_self hy)) (by positivity)
  have hc : ContinuousOn (fun x => Q x - q x) (Icc a t) :=
    (h.cq.continuousOn.mono (Icc_subset_Icc le_rfl ht.2.le)).sub
      (h'.cq.continuousOn.mono (Icc_subset_Icc le_rfl ht'.2.le))
  have z : Q a - q a = 0 := by rw [h.qa, h'.qa, sub_zero]
  have bound (x : ℝ) (hx : x ∈ Ioo a t) :
      ∃ v : ℝ, HasDerivAt (fun y => Q y - q y) v x ∧ |v| ≤ (6 * |Λ| * (b-a))*M := by
    have hxB : x ∈ Ioo a b := ⟨hx.1, hx.2.trans ht.2⟩
    have hxD : x ∈ Ioo a d := ⟨hx.1, hx.2.trans ht'.2⟩
    refine ⟨_, (dif h.cq hxB).fun_sub (dif h'.cq hxD), ?_⟩
    have he := slope_bound hx.1 (fc.mono (Icc_subset_Icc le_rfl hx.2.le))
      (fun y hy => fd y ⟨hy.1, hy.2.trans hx.2⟩)
    simp only [F, hs, sub_self, sub_zero, derivWithin_of_mem_nhds (Icc_mem_nhds hxB.1 hxB.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hxD.1 hxD.2)] at he
    refine he.trans ?_
    rw [mul_right_comm (6 * |Λ|) (b-a)]
    exact mul_le_mul_of_nonneg_left (by linarith [hxB.2]) (by positivity)
  simpa only [z, sub_zero] using slope_bound ht.1 hc bound

#print axioms slope_bound
#print axioms delta

end PC3461.NegativeEstimates
