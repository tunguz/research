import NegativeBound

/- A section of the negative-Lambda shooting problem in the original
volume coordinate. All derivatives at the axes are taken from within. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeSection

variable {a b t K N : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

private theorem cross_after (h : Negative.System (-1) 1 K a b G P Q)
    (ha : a ≤ t) (ht : t < b)
    (pos : 0 < derivWithin Q I t + N * Real.sqrt (Q t)) :
    ∃ x ∈ Ioo t b, deriv Q x / Real.sqrt (Q x) = -N := by
  have cd := (h.cq.derivWithin (uniqueDiffOn_Icc h.ordered) (m := ∞) (by simp)).continuousOn
  let f := fun x => derivWithin Q I x + N * Real.sqrt (Q x)
  have cf : ContinuousOn f I := cd.add (continuousOn_const.mul h.cq.continuousOn.sqrt)
  have neg : f b < 0 := by simpa [f, h.qb] using h.lb
  obtain ⟨x, hx, e⟩ := intermediate_value_Ioo' ht.le
    (cf.mono (Icc_subset_Icc ha le_rfl)) (show (0 : ℝ) ∈ Ioo (f b) (f t) from ⟨neg,pos⟩)
  have hi : x ∈ J := ⟨ha.trans_lt hx.1, hx.2⟩
  refine ⟨x,hx,(div_eq_iff (Real.sqrt_pos.mpr (h.pq x hi)).ne').mpr ?_⟩
  unfold f at e
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)] at e
  linarith

/-- In particular, every section with N ≥ 3 is attained. -/
theorem crossing (h : Negative.System (-1) 1 K a b G P Q) (N : ℝ) :
    ∃ x ∈ J, deriv Q x / Real.sqrt (Q x) = -N := by
  exact cross_after h le_rfl h.ordered (by simpa [h.qa] using h.la)

private theorem small (h : Negative.System (-1) 1 K a b G P Q)
    {F : ℝ → ℝ} (cf : ContDiffOn ℝ ∞ F I) (pf : ∀ x ∈ I, 0 < F x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ J, b - x < δ → |Real.sqrt (Q x) * (deriv F x / F x)| < ε := by
  have cd := (cf.derivWithin (uniqueDiffOn_Icc h.ordered) (m := ∞) (by simp)).continuousOn
  let f := fun x => Real.sqrt (Q x) * (derivWithin F I x / F x)
  have c : ContinuousOn f I :=
    h.cq.continuousOn.sqrt.mul (cd.div cf.continuousOn (fun x hx => (pf x hx).ne'))
  obtain ⟨δ, hd, bound⟩ := Metric.continuousWithinAt_iff.mp
    (c b (right_mem_Icc.mpr h.ordered.le)) ε he
  refine ⟨δ,hd,?_⟩
  intro x hx near
  have dist_lt : dist x b < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.2)]
    exact near
  have lim := bound (Ioo_subset_Icc_self hx) dist_lt
  simpa only [Real.dist_eq, f, h.qb, Real.sqrt_zero, zero_mul, sub_zero,
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] using lim

/-- Every sufficiently large section occurs as close as desired to
the right axis with both scaled velocities as small as desired. -/
theorem near_axis (h : Negative.System (-1) 1 K a b G P Q)
    (ht : t ∈ J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∃ x ∈ Ioo t b, deriv Q x / Real.sqrt (Q x) = -N ∧
      |Real.sqrt (Q x) * (deriv G x / G x)| < ε ∧
      |Real.sqrt (Q x) * (deriv P x / P x)| < ε := by
  obtain ⟨δ, hd, sg⟩ := small h h.cg h.pg he
  obtain ⟨η, hn, sp⟩ := small h h.cp h.pp he
  obtain ⟨s, hs, sb⟩ := exists_between (show max t (max (b-δ) (b-η)) < b from
    max_lt ht.2 (max_lt (sub_lt_self b hd) (sub_lt_self b hn)))
  obtain ⟨ts, ds, ns⟩ := (show t < s ∧ b-δ < s ∧ b-η < s by simpa [max_lt_iff] using hs)
  have as' := ht.1.trans ts
  have qs := Real.sqrt_pos.mpr (h.pq s ⟨as',sb⟩)
  filter_upwards [eventually_gt_atTop (-derivWithin Q I s / Real.sqrt (Q s))] with N hN
  obtain ⟨x,hx,eq⟩ := cross_after (N := N) h as'.le sb (by linarith [(div_lt_iff₀ qs).mp hN])
  have ab : x ∈ J := ⟨as'.trans hx.1,hx.2⟩
  exact ⟨x,⟨ts.trans hx.1,hx.2⟩,eq,sg x ab (by linarith [hx.1]),sp x ab (by linarith [hx.1])⟩

#print axioms crossing
#print axioms near_axis
end PC3461.NegativeSection
end
