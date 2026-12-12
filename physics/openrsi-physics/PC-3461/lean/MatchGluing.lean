import MatchEnergy
import MatchJoin

/- The opposite slope chosen by analytic inversion fixes the volume
scale. Reflect in that same volume coordinate, then join at one point.
Analyticity at the junction follows from the ordinary equation. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {w v : ℝ → S} {a b : Data} {x y t r K : ℝ}

def back (v : ℝ → S) (r t : ℝ) := rev (v (r-t))

theorem back_flow (h : Flow K v (r-t)) : Flow K (back v r) t := by
  have d := h.2.scomp t ((hasDerivAt_id' t).const_sub r)
  refine ⟨h.1,?_⟩
  refine (((d₁ (d₁ d)).prodMk ((d₁ (d₂ (d₁ d))).prodMk
    ((d₁ (d₂ (d₂ (d₁ d)))).fun_neg.prodMk (d₂ (d₂ (d₂ (d₁ d))))))).prodMk
    ((d₁ (d₂ d)).fun_neg.prodMk (d₂ (d₂ d)).fun_neg)).congr_deriv ?_
  simp [back,rev,vector,neg_div]

theorem joined (h : Launch a w x) (d : Launch b v y)
    (k : b.2.2.2=a.2.2.2) (e : w x=rev (v y)) :
    let u := splice w (back v (x+y)) x
    (∀ t ∈ Ioo 0 (x+y), Flow a.2.2.2 u t) ∧ u 0=axis a ∧ u (x+y)=rev (axis b) ∧
    AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ u (x+y) ∧
    HasDerivAt (Q u) a.2.2.1 0 ∧ HasDerivAt (Q u) (-b.2.2.1) (x+y) := by
  intro u
  have l : u =ᶠ[𝓝 0] w := splice_left _ _ h.time
  have m : u =ᶠ[𝓝 (x+y)] back v (x+y) := splice_right _ _ (lt_add_of_pos_right _ d.time)
  have e₀ : back v (x+y) (x+y)=rev (axis b) := by simp [back,d.start]
  have c : AnalyticAt ℝ (fun t => v (x+y-t)) (x+y) :=
    (show AnalyticAt ℝ v (x+y-(x+y)) by simpa using d.germ).comp
      (f:=fun t => x+y-t) (by fun_prop)
  have an : AnalyticAt ℝ (back v (x+y)) (x+y) := by
    have ar : AnalyticAt ℝ rev (v (x+y-(x+y))) := by unfold rev; fun_prop
    exact ar.comp (f:=fun t => v (x+y-t)) c
  refine ⟨?_,l.self_of_nhds.trans h.start,m.self_of_nhds.trans e₀,h.germ.congr l.symm,
    an.congr m.symm,h.slope.congr_of_eventuallyEq (l.mono fun _ i => congrArg
      (fun z => z.1.2.2.2) i),?_⟩
  · intro t ht
    have f (s : ℝ) (hs : s ∈ Ico x (x+y)) : Flow a.2.2.2 (back v (x+y)) s := by
      rw [← k]
      exact back_flow (d.flow _ ⟨sub_pos.mpr hs.2,by linarith [hs.1]⟩)
    rcases lt_trichotomy t x with lt|rfl|gt
    · exact (h.flow t ⟨ht.1,lt.le⟩).congr (splice_left _ _ lt)
    · exact (h.flow t ⟨ht.1,le_rfl⟩).splice (f t ⟨le_rfl,ht.2⟩) (by simp [back,e])
    exact (f t ⟨gt.le,ht.2⟩).congr (splice_right _ _ gt)
  have dy : HasDerivAt (Q v) b.2.2.1 (x+y-(x+y)) := by rw [sub_self]; exact d.slope
  have j : HasDerivAt (Q (back v (x+y))) (-b.2.2.1) (x+y) := by
    simpa only [mul_neg_one] using! dy.comp (x+y) ((hasDerivAt_id' _).const_sub (x+y))
  exact j.congr_of_eventuallyEq (m.mono fun _ i => congrArg (fun z => z.1.2.2.2) i)

theorem glue (h : Launch a w x) (d : Launch b v y)
    (k : b.2.2.2=a.2.2.2) (e : w x=rev (v y)) (s : a.2.2.1=1) (p : 0<a.2.2.2) :
    Negative.Opposite a.2.2.2 (a.1,a.2.1) (b.1,b.2.1) := by
  let u := splice w (back v (x+y)) x
  obtain ⟨f,l,m,c,i,q,r⟩ := joined h d k e
  have t := add_pos h.time d.time
  have ne (z : ℝ) (hz : z ∈ Ioo 0 (x+y)) : ∀ᶠ a' in 𝓝 z, Flow a.2.2.2 u a' :=
    (isOpen_Ioo.eventually_mem hz).mono f
  have an (z : ℝ) (hz : z ∈ Icc 0 (x+y)) : AnalyticAt ℝ u z := by
    rcases hz.1.eq_or_lt with rfl|hl
    · exact c
    rcases hz.2.eq_or_lt with eq|hr
    · rw [eq]; exact i
    exact solution_analytic (ne z ⟨hl,hr⟩)
  have ok (z : ℝ) (hz : z ∈ Icc 0 (x+y)) : 0<G u z ∧ 0<P u z := by
    rcases hz.1.eq_or_lt with rfl|hl
    · change 0<(u 0).1.1 ∧ 0<(u 0).1.2.1
      unfold u
      rw [l]
      exact ⟨h.pos.1,h.pos.2.1⟩
    rcases hz.2.eq_or_lt with eq|hr
    · change 0<(u z).1.1 ∧ 0<(u z).1.2.1
      unfold u
      rw [eq,m]
      exact ⟨d.pos.1,d.pos.2.1⟩
    have pr := (f z ⟨hl,hr⟩).1
    exact ⟨pr.1,pr.2.1⟩
  have q₀ := q.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc t 0 (left_mem_Icc.mpr t.le))
  have q₁ := r.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc t _ (right_mem_Icc.mpr t.le))
  refine ⟨p,x+y,G u,P u,Q u,?_,q₀.trans s,?_,?_⟩
  · refine ⟨t,fun z hz => (position (an _ hz)).1.contDiffAt.contDiffWithinAt,
      fun z hz => (position (an _ hz)).2.1.contDiffAt.contDiffWithinAt,
      fun z hz => (position (an _ hz)).2.2.contDiffAt.contDiffWithinAt,
      fun z hz => (ok _ hz).1,fun z hz => (ok _ hz).2,fun z hz => (f _ hz).1.2.2,
      ?_,?_,q₀.symm ▸ h.pos.2.2,q₁.symm ▸ neg_lt_zero.mpr d.pos.2.2,?_,?_,?_⟩
    · simp only [Q,u,l,axis]
    · simp only [Q,u,m,rev,axis]
    · intro z hz
      exact (equations (ne _ hz)).1.congr_deriv (by ring)
    · intro z hz
      exact (equations (ne _ hz)).2.1.congr_deriv (by ring)
    intro z hz
    exact (equations (ne _ hz)).2.2.congr_deriv (by ring)
  · simp only [G,P,u,l,axis]
  simp only [G,P,u,m,rev,axis]

#print axioms joined
#print axioms glue
end PC3461.Match
end
