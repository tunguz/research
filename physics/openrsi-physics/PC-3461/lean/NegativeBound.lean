import NegativeSystem

/- Sharp obstruction for the normalized negative cosmological constant.
The combination of fluxes 2 Q G'/G + Q P'/P is monotone at and above
the threshold. Its two zero endpoint values then force G = 1/3. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeBound
open PositiveReduction

variable {K a b : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

private theorem critical {g l j : ℝ} (hg : 0 < g) (hl : 0 < l) (hj : 0 < j)
    (hk : 32/729 ≤ g^3*l^2*j) (hd : 6*g+l+j-4 ≤ 0) :
    g = 1/3 ∧ 6*g+l+j-4 = 0 := by
  have e : 27*(g^3*l^2*j) ≤ 4*(g*(l+j))^3 := by
    linarith only [show 0 ≤ g^3*(l-2*j)^2*(4*l+j) by positivity]
  have lower : (2:ℝ)/3 ≤ g*(l+j) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
    linarith
  have upper : g*(l+j) ≤ g*(4-6*g) := mul_le_mul_of_nonneg_left (by linarith) hg.le
  have eq : g = 1/3 := by nlinarith [sq_nonneg (g-1/3)]
  subst g
  constructor <;> linarith

theorem contFlux {W : ℝ → ℝ} (h : Negative.System (-1) 1 K a b G P Q)
    (hw : ContDiffOn ℝ ∞ W I) (hp : ∀ x ∈ I, 0 < W x) :
    ContinuousOn (fun x => Q x * (deriv W x / W x)) I := by
  have cd := (hw.derivWithin (uniqueDiffOn_Icc h.ordered) (m := ∞) (by simp)).continuousOn
  apply (h.cq.continuousOn.mul (cd.div hw.continuousOn (fun x hx => (hp x hx).ne'))).congr
  intro x hx
  rcases hx.1.eq_or_lt with eq|l
  · subst x; simp [h.qa]
  rcases hx.2.eq_or_lt with eq|r
  · subst x; simp [h.qb]
  simp only [Pi.mul_apply, Pi.div_apply, derivWithin_of_mem_nhds (Icc_mem_nhds l r)]

theorem sharp (h : Negative.System (-1) 1 K a b G P Q) : K < 32/729 := by
  by_contra! hk
  have hk0 : 0 < K := by linarith
  let F := fun x => 2*(Q x * (deriv G x/G x)) + Q x * (deriv P x/P x)
  let H := fun x => 6*G x + P x/G x + K/(G x*P x^2) - 4
  have bound (x : ℝ) (hx : x ∈ J) (hn : H x ≤ 0) : G x = 1/3 ∧ H x = 0 := by
    have hg := h.pg x (Ioo_subset_Icc_self hx)
    have hp := h.pp x (Ioo_subset_Icc_self hx)
    refine critical (l := P x/G x) (j := K/(G x*P x^2)) hg
      (by positivity) (by positivity) ?_ hn
    apply hk.trans_eq
    field_simp
  have cf : ContinuousOn F I :=
    (continuousOn_const.mul (contFlux h h.cg h.pg)).add (contFlux h h.cp h.pp)
  have df (x : ℝ) (hx : x ∈ J) : HasDerivAt F (H x) x := by
    refine (((h.u x hx).const_mul 2).fun_add (h.v x hx)).congr_deriv ?_
    unfold H
    ring
  have hm : MonotoneOn F I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := H) (convex_Icc _ _) cf
    · rw [interior_Icc]
      exact fun x hx => (df x hx).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      by_contra! hn
      exact hn.ne (bound x hx hn.le).2
  have fzero (x : ℝ) (hx : x ∈ I) : F x = 0 := by
    have ea : F a = 0 := by simp [F, h.qa]
    have eb : F b = 0 := by simp [F, h.qb]
    exact le_antisymm ((hm hx (right_mem_Icc.mpr h.ordered.le) hx.2).trans_eq eb)
      (ea.symm.trans_le (hm (left_mem_Icc.mpr h.ordered.le) hx hx.1))
  have ddq (x : ℝ) (hx : x ∈ J) : HasDerivAt (deriv Q) 0 x := by
    have hd : HasDerivAt F 0 x := by
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
      exact fzero t ht
    have eg := (bound x hx ((df x hx).unique hd).le).1
    exact (h.acc x hx).congr_deriv (by rw [eg]; norm_num)
  have hd : DifferentiableOn ℝ (deriv Q) J :=
    fun x hx => (ddq x hx).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv (deriv Q)) 0 J := fun x hx => (ddq x hx).deriv
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope Q (deriv Q) h.ordered h.cq.continuousOn
    (fun _ hx => dif h.cq hx)
  rw [h.qa, h.qb, sub_self, zero_div] at hz'
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope Q (deriv Q) hz.1
    (h.cq.continuousOn.mono (Icc_subset_Icc le_rfl hz.2.le))
    (fun _ hx => dif h.cq ⟨hx.1, hx.2.trans hz.2⟩)
  have htJ : t ∈ J := ⟨ht.1, ht.2.trans hz.2⟩
  rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd he htJ hz, hz', h.qa,
    sub_zero] at ht'
  exact (div_pos (h.pq z hz) (sub_pos.mpr hz.1)).ne ht'

/-- The warp factor stays below the normalized threshold, even at the
axes. At a maximizer the flux vanishes. If its derivative were positive
nearby, the sign of the warp derivative would rule out a maximum. -/
theorem warp_lt (h : Negative.System (-1) 1 K a b G P Q) :
    ∀ x ∈ I, G x < 1 := by
  obtain ⟨z, hz, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.ordered.le) h.cg.continuousOn
  let F := fun x => Q x * (deriv G x/G x)
  let H := fun x => P x/G x - 2*1 - 2*(-1)*G x
  have cf : ContinuousOn F I := contFlux h h.cg h.pg
  have ch : ContinuousOn H I := ((h.cp.continuousOn.div h.cg.continuousOn
    (fun x hx => (h.pg x hx).ne')).sub continuousOn_const).sub
      (continuousOn_const.mul h.cg.continuousOn)
  have fz : F z = 0 := by
    rcases hz.1.eq_or_lt with eq|l
    · subst z; simp [F, h.qa]
    rcases hz.2.eq_or_lt with eq|r
    · subst z; simp [F, h.qb]
    simp [F, (hm.isLocalMax (Icc_mem_nhds l r)).deriv_eq_zero]
  intro x hx
  by_contra! hn
  have hgz : 1 ≤ G z := hn.trans (hm hx)
  have hh : 0 < H z := by
    unfold H
    linarith [div_pos (h.pp z hz) (h.pg z hz)]
  obtain ⟨ε, he, hs⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((ch z hz).preimage_mem_nhdsWithin (Ioi_mem_nhds hh))
  have inc {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b)
      (hl : z-ε < c) (hr : d < z+ε) (hcd : c < d) : F c < F d := by
    obtain ⟨s, hsd, es⟩ := exists_hasDerivAt_eq_slope F H hcd
      (cf.mono (Icc_subset_Icc hc hd))
      (fun t ht => h.u t ⟨hc.trans_lt ht.1, ht.2.trans_le hd⟩)
    have mem : s ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hsd.1, hsd.2]
    have hp : 0 < H s := hs ⟨mem, hc.trans hsd.1.le, hsd.2.le.trans hd⟩
    rw [es] at hp
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hcd)).mp hp)
  rcases hz.2.eq_or_lt with eq|lt
  · obtain ⟨y, hy, hyz⟩ := exists_between
      (max_lt (eq ▸ h.ordered : a < z) (show z-ε < z by linarith))
    obtain ⟨ay, yl⟩ := max_lt_iff.mp hy
    obtain ⟨t, ht, et⟩ := exists_hasDerivAt_eq_slope G (deriv G) hyz
      (h.cg.continuousOn.mono (Icc_subset_Icc ay.le hz.2))
      (fun _ hv => dif h.cg ⟨ay.trans hv.1, hv.2.trans_le hz.2⟩)
    have hit : t ∈ J := ⟨ay.trans ht.1, ht.2.trans_le hz.2⟩
    have ht0 : 0 ≤ deriv G t := et.symm ▸ div_nonneg
      (sub_nonneg.mpr (hm ⟨ay.le, hyz.le.trans hz.2⟩)) (sub_nonneg.mpr hyz.le)
    have ft : 0 ≤ F t := mul_nonneg (h.pq t hit).le
      (div_nonneg ht0 (h.pg t (Ioo_subset_Icc_self hit)).le)
    exact (inc hit.1.le hz.2 (yl.trans ht.1) (by linarith) ht.2).not_ge (fz.trans_le ft)
  · obtain ⟨y, hzy, hy⟩ := exists_between (lt_min lt (show z < z+ε by linarith))
    obtain ⟨yb, yr⟩ := lt_min_iff.mp hy
    obtain ⟨t, ht, et⟩ := exists_hasDerivAt_eq_slope G (deriv G) hzy
      (h.cg.continuousOn.mono (Icc_subset_Icc hz.1 yb.le))
      (fun _ hv => dif h.cg ⟨hz.1.trans_lt hv.1, hv.2.trans yb⟩)
    have hit : t ∈ J := ⟨hz.1.trans_lt ht.1, ht.2.trans yb⟩
    have ht0 : deriv G t ≤ 0 := et.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm ⟨hz.1.trans hzy.le, yb.le⟩)) (sub_nonneg.mpr hzy.le))
    have ft : F t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h.pq t hit).le
      (div_nonpos_of_nonpos_of_nonneg ht0 (h.pg t (Ioo_subset_Icc_self hit)).le)
    exact (inc hz.1 hit.2.le (by linarith) (ht.2.trans yr) ht.1).not_ge (ft.trans_eq fz.symm)

#print axioms warp_lt
#print axioms sharp
end PC3461.NegativeBound
end
