import MatchODE

/- Recover the position variables and the two logarithmic fluxes from
an ordinary trajectory. The axis is tested as a one-sided solution. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open AdSOrbit

def G (w : ℝ → S) (x : ℝ) := (w x).1.1
def P (w : ℝ → S) (x : ℝ) := (w x).1.2.1
def Q (w : ℝ → S) (x : ℝ) := (w x).1.2.2.2

def state (g p q : ℝ → ℝ) (t : ℝ) : S :=
  ((g t,p t,deriv q t,q t),q t*(deriv g t/g t),q t*(deriv p t/p t))

variable {w : ℝ → S} {x t K : ℝ} {a : Data}

theorem Flow.R (d : Flow K w t) : HasDerivAt (Q w) (w t).1.2.2.1 t :=
  d₂ (d₂ (d₂ (d₁ d.2)))

theorem Flow.U (d : Flow K w t) : Q w t * (deriv (G w) t/G w t)=(w t).2.1 := by
  have b : HasDerivAt (G w) (G w t*(w t).2.1/Q w t) t := d₁ (d₁ d.2)
  have g : 0 < G w t := d.1.1
  have q : 0 < Q w t := d.1.2.2
  rw [b.deriv]
  field_simp

theorem Flow.V (d : Flow K w t) : Q w t * (deriv (P w) t/P w t)=(w t).2.2 := by
  have b : HasDerivAt (P w) (P w t*(w t).2.2/Q w t) t := d₁ (d₂ (d₁ d.2))
  have p : 0 < P w t := d.1.2.1
  have q : 0 < Q w t := d.1.2.2
  rw [b.deriv]
  field_simp

theorem Flow.state (d : Flow K w t) : Match.state (G w) (P w) (Q w) t = w t := by
  rw [Match.state,d.R.deriv,d.U,d.V]
  rfl

theorem equations (h : ∀ᶠ y in 𝓝 t, Flow K w y) :
    HasDerivAt (deriv (Q w)) (-2+6*G w t) t ∧
    HasDerivAt (fun y => Q w y * (deriv (G w) y/G w y)) (P w t/G w t - 2+2*G w t) t ∧
    HasDerivAt (fun y => Q w y * (deriv (P w) y/P w y))
      (K/(G w t * P w t ^ 2)-P w t/G w t + 2*G w t) t := by
  have d := h.self_of_nhds.2
  exact ⟨(d₁ (d₂ (d₂ (d₁ d)))).congr_of_eventuallyEq (h.mono fun _ l => l.R.deriv),
    (d₁ (d₂ d)).congr_of_eventuallyEq (h.mono fun _ l => l.U),
    (d₂ (d₂ d)).congr_of_eventuallyEq (h.mono fun _ l => l.V)⟩

theorem position (h : AnalyticAt ℝ w t) :
    AnalyticAt ℝ (G w) t ∧ AnalyticAt ℝ (P w) t ∧ AnalyticAt ℝ (Q w) t := by
  unfold G P Q
  exact ⟨analyticAt_fst.comp (analyticAt_fst.comp h),
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_fst.comp h)),
    analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_fst.comp h)))⟩

theorem Launch.near (h : Launch a w x) (ht : t ∈ Ioo 0 x) :
    ∀ᶠ y in 𝓝 t, Flow a.2.2.2 w y :=
  (isOpen_Ioo.eventually_mem ht).mono fun _ hy => h.flow _ ⟨hy.1,hy.2.le⟩

theorem Launch.at_axis (h : Launch a w x) :
    ∃ b, RightGerm a.1 a.2.1 a.2.2.1 a.2.2.2 b (G w) (P w) (Q w) := by
  obtain ⟨b,hb,u⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    ((h.germ.eventually_analyticAt.and (gt_mem_nhds h.time)).filter_mono
      (nhdsWithin_le_nhds (s := Ici 0)))
  have ht (y : ℝ) (hy : y ∈ Icc 0 b) : y < x := (u hy).2
  have he (y : ℝ) (hy : y ∈ Ioo 0 b) := h.near ⟨hy.1,ht y (Ioo_subset_Icc_self hy)⟩
  have pr (y : ℝ) (hy : y ∈ Icc 0 b) : 0 < G w y ∧ 0 < P w y := by
    rcases hy.1.eq_or_lt with rfl | i
    · simp only [G,P,h.start,axis]
      exact ⟨h.pos.1,h.pos.2.1⟩
    have p := (h.flow y ⟨i,(ht y hy).le⟩).1
    exact ⟨p.1,p.2.1⟩
  refine ⟨b,hb,fun _ hy => (position (u hy).1).1.contDiffAt.contDiffWithinAt,
    fun _ hy => (position (u hy).1).2.1.contDiffAt.contDiffWithinAt,
    fun _ hy => (position (u hy).1).2.2.contDiffAt.contDiffWithinAt,
    by simp [G,h.start,axis],by simp [P,h.start,axis],by simp [Q,h.start,axis],
    h.slope.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb 0 (left_mem_Icc.mpr hb.le)),
    fun _ hy => (pr _ hy).1,fun _ hy => (pr _ hy).2,
    fun _ hy => (he _ hy).self_of_nhds.1.2.2,
    fun _ hy => (equations (he _ hy)).1,fun _ hy => (equations (he _ hy)).2.1,
    fun _ hy => (equations (he _ hy)).2.2⟩

#print axioms equations
#print axioms Launch.at_axis
end PC3461.Match
end
