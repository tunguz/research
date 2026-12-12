import AdSOrbit

/- Local uniqueness for the regular-singular system
     U' = F(U,W/x), W' = H(U), U(0)=A, W(0)=0.
   The derivative hypotheses apply only at positive x. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSUniqueField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Flow (F : E × E → E) (H : E → E) (A : E) (U W : ℝ → E) : Prop where
  u0 : U 0 = A
  w0 : W 0 = 0
  cu : ContinuousWithinAt U (Ioi 0) 0
  cw : ContinuousWithinAt W (Ioi 0) 0
  du : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt U (F (U x,x⁻¹ • W x)) x
  dw : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt W (H (U x)) x

variable {F : E × E → E} {H : E → E} {A : E} {U W u w : ℝ → E}

theorem Flow.limit (h : Flow F H A U W) (hH : ContinuousAt H A) :
    Tendsto (fun x : ℝ => x⁻¹ • W x) (𝓝[>] 0) (𝓝 (H A)) := by
  have d : HasDerivWithinAt W (H A) (Ici 0) 0 := by
    obtain ⟨b,hb,hd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h.dw
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (s := Ioc 0 b) (fun x hx => (hd hx).differentiableAt.differentiableWithinAt)
      (h.cw.mono Ioc_subset_Ioi_self) (Ioc_mem_nhdsGT hb) ?_
    rw [← h.u0] at hH ⊢
    exact (hH.tendsto.comp h.cu).congr' (h.dw.mono fun _ hy => hy.deriv.symm)
  have e := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp d.Ioi_of_Ici
  exact e.congr (fun x => by simp [slope_def_module, h.w0])

private theorem continuous {t : ℝ} (c : ContinuousWithinAt U (Ioi 0) 0)
    (d : ∀ x ∈ Ioc 0 t, DifferentiableAt ℝ U x) : ContinuousOn U (Icc 0 t) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hl
  · subst x
    exact (continuousWithinAt_insert_self.mpr c).mono (by
      rw [Ioi_insert]; exact Icc_subset_Ici_self)
  · exact (d _ ⟨hl,hx.2⟩).continuousAt.continuousWithinAt

private theorem step {t M : ℝ} (ht : 0 < t) (hm : 0 ≤ M)
    (c : ContinuousWithinAt U (Ioi 0) 0) (init : U 0 = 0)
    (d : ∀ x ∈ Ioc 0 t, ∃ v : E, HasDerivAt U v x ∧ ‖v‖ ≤ M) :
    ‖U t‖ ≤ M*t := by
  have lim : Tendsto (fun y => ‖U t - U y‖) (𝓝[>] 0) (𝓝 ‖U t‖) := by
    have h := (tendsto_const_nhds (x := U t) |>.sub c.tendsto).norm
    rwa [init, sub_zero] at h
  apply le_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT ht] with y hy
  refine ((convex_Ioc 0 t).norm_image_sub_le_of_norm_deriv_le (C := M)
    (fun x hx => ?_) (fun x hx => ?_) hy (right_mem_Ioc.mpr ht)).trans ?_
  · obtain ⟨_,dv,_⟩ := d x hx
    exact dv.differentiableAt
  · obtain ⟨_,dv,le⟩ := d x hx
    rwa [dv.deriv]
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hy.1.le) hm

private theorem lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → E} {g p : ℝ → X} {B : X}
    (h : ContDiffAt ℝ 1 f B) (hg : Tendsto g (𝓝[>] 0) (𝓝 B))
    (hp : Tendsto p (𝓝[>] 0) (𝓝 B)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ‖f (g x)-f (p x)‖ ≤ C*‖g x-p x‖ := by
  obtain ⟨C,S,hS,hc⟩ := h.exists_lipschitzOnWith
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [hg hS, hp hS] with x hx hy
  exact hc.norm_sub_le hx hy

/-- The singular factor 1/x cancels against the length x of the interval
on which the W difference is estimated. Maximizing the U difference
on a short closed interval then gives a strict contraction. -/
theorem unique (h : Flow F H A U W) (k : Flow F H A u w)
    (hF : ContDiffAt ℝ 1 F (A,H A)) (hH : ContDiffAt ℝ 1 H A) :
    U =ᶠ[𝓝[>] 0] u ∧ W =ᶠ[𝓝[>] 0] w := by
  have cu : Tendsto U (𝓝[>] 0) (𝓝 A) := h.u0 ▸ h.cu.tendsto
  have cv : Tendsto u (𝓝[>] 0) (𝓝 A) := k.u0 ▸ k.cu.tendsto
  obtain ⟨C,c0,cs⟩ := lip hH cu cv
  obtain ⟨D,d0,ds⟩ := lip hF (cu.prodMk_nhds (h.limit hH.continuousAt))
    (cv.prodMk_nhds (k.limit hH.continuousAt))
  let L := D * (1+C)
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), L*x < 1 := by
    have c : ContinuousAt (fun x : ℝ => L*x) 0 := by fun_prop
    exact (c.eventually_lt continuousAt_const (by simp : L*0 < 1)).filter_mono nhdsWithin_le_nhds
  have near := h.du.and (k.du.and (h.dw.and (k.dw.and (cs.and (ds.and small)))))
  obtain ⟨t,ht,all⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  change 0 < t at ht
  have ctr : ContinuousOn (fun x => ‖U x - u x‖) (Icc 0 t) :=
    ((continuous h.cu (fun _ hx => (all hx).1.differentiableAt)).sub
      (continuous k.cu (fun _ hx => (all hx).2.1.differentiableAt))).norm
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) ctr
  let M := ‖U s-u s‖
  have m0 : 0 ≤ M := norm_nonneg _
  have upper (x : ℝ) (hx : x ∈ Icc 0 t) : ‖U x - u x‖ ≤ M := top hx
  have Wle (x : ℝ) (hx : x ∈ Ioc 0 t) : ‖W x - w x‖ ≤ C*M*x := by
    refine step (U := fun y => W y - w y) hx.1 (mul_nonneg c0 m0)
      (h.cw.sub k.cw) (by rw [h.w0,k.w0,sub_zero]) ?_
    intro y hy
    have yt : y ∈ Ioc 0 t := ⟨hy.1,hy.2.trans hx.2⟩
    obtain ⟨_,_,dw,dw',l,_⟩ := all yt
    exact ⟨_,dw.fun_sub dw',l.trans (mul_le_mul_of_nonneg_left
      (upper y (Ioc_subset_Icc_self yt)) c0)⟩
  have mz : M = 0 := by
    by_contra! nz
    have pos := lt_of_le_of_ne m0 (Ne.symm nz)
    have sp : 0 < s := by
      rcases hs.1.eq_or_lt with e|p
      · exact False.elim (nz (by simp only [M, ← e, h.u0, k.u0, sub_self, norm_zero]))
      · exact p
    have low : M ≤ L*M*s := by
      refine step (U := fun y => U y - u y) sp (mul_nonneg (by unfold L; positivity) m0)
        (h.cu.sub k.cu) (by rw [h.u0,k.u0,sub_self]) ?_
      intro y hy
      have yt : y ∈ Ioc 0 t := ⟨hy.1,hy.2.trans hs.2⟩
      obtain ⟨du,du',_,_,_,l,_⟩ := all yt
      refine ⟨_,du.fun_sub du',l.trans ?_⟩
      have vl : ‖y⁻¹ • W y - y⁻¹ • w y‖ ≤ C*M := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy.1,
          inv_mul_le_iff₀ hy.1, mul_comm y]
        exact Wle y yt
      have ul := upper y (Ioc_subset_Icc_self yt)
      unfold L
      rw [mul_assoc D, Prod.norm_def]
      exact mul_le_mul_of_nonneg_left (max_le (by simp; nlinarith)
        (by simpa [add_mul] using vl.trans (le_add_of_nonneg_left m0))) d0
    have sl : L*s < 1 := (all (show s ∈ Ioc 0 t from ⟨sp,hs.2⟩)).2.2.2.2.2.2
    nlinarith [mul_lt_mul_of_pos_right sl pos]
  have i : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioc 0 t := Ioc_mem_nhdsGT ht
  constructor
  · exact i.mono fun x hx => sub_eq_zero.mp (norm_le_zero_iff.mp
      ((upper x (Ioc_subset_Icc_self hx)).trans mz.le))
  · exact i.mono fun x hx => sub_eq_zero.mp (norm_le_zero_iff.mp
      (by simpa only [mz,mul_zero,zero_mul] using Wle x hx))

#print axioms Flow.limit
#print axioms unique
end PC3461.AdSUniqueField
end
