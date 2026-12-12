import MatchProfiles

/- The regular state reached at a specified volume coordinate is unique.
This removes any arbitrary choice of an interior orbit from the test. -/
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

theorem state_right {g p q g' p' q' : ℝ → ℝ}
    (h : g =ᶠ[𝓝[>] 0] g' ∧ p =ᶠ[𝓝[>] 0] p' ∧ q =ᶠ[𝓝[>] 0] q') :
    state g p q =ᶠ[𝓝[>] 0] state g' p' q' := by
  filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr h.1,
    eventually_eventually_nhdsWithin.mpr h.2.1,eventually_eventually_nhdsWithin.mpr h.2.2]
    with x hx u v w
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx)] at u v w
  simp only [state,EventuallyEq.deriv_eq u,EventuallyEq.deriv_eq v,EventuallyEq.deriv_eq w,
    u.self_of_nhds,v.self_of_nhds,w.self_of_nhds]

variable {a : Data} {w v : ℝ → S} {x y t : ℝ}

theorem Launch.limit (h : Launch a w x) : ContinuousOn w (Icc 0 x) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|i
  · exact h.germ.continuousAt.continuousWithinAt
  exact (h.flow t ⟨i,ht.2⟩).2.continuousAt.continuousWithinAt

theorem Launch.profile (h : Launch a w x) {g p q : ℝ → ℝ}
    (b : RightGerm a.1 a.2.1 a.2.2.1 a.2.2.2 y g p q) :
    w =ᶠ[𝓝[>] 0] state g p q := by
  obtain ⟨_,d⟩ := h.at_axis
  filter_upwards [state_right (RightGerm.unique h.pos.2.2 d b),Ioo_mem_nhdsGT h.time] with t ht i
  exact (h.flow t ⟨i.1,i.2.le⟩).state.symm.trans ht

theorem Launch.unique (h : Launch a w x) (d : Launch a v x) : EqOn w v (Icc 0 x) := by
  obtain ⟨_,u⟩ := h.at_axis
  have e := (h.profile u).trans (d.profile u).symm
  obtain ⟨t,ht,et⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 x from Ioo_mem_nhdsGT h.time).and
    (eventually_eventually_nhdsWithin.mpr e)).exists
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht.1)] at et
  have l : AnalyticOnNhd ℝ w (Ioo 0 x) := fun _ hy => solution_analytic (h.near hy)
  have r : AnalyticOnNhd ℝ v (Ioo 0 x) := fun _ hy => solution_analytic (d.near hy)
  exact (l.eqOn_of_preconnected_of_eventuallyEq r isPreconnected_Ioo ht et).of_subset_closure
    h.limit d.limit Ioo_subset_Icc_self (by rw [closure_Ioo h.time.ne])

theorem Launch.shrink (h : Launch a w x) (hy : 0 < y) (yx : y ≤ x) : Launch a w y :=
  ⟨hy,h.pos,h.start,h.germ,h.slope,fun t ht => h.flow t ⟨ht.1,ht.2.trans yx⟩⟩

def Can (a : Data) (x : ℝ) := ∃ w, Launch a w x

open Classical in
def shot (a : Data) (x : ℝ) : S :=
  if h : Can a x then h.choose x else 0

theorem Launch.shot (h : Launch a w x) : Match.shot a x=w x := by
  have b : Can a x := ⟨w,h⟩
  rw [Match.shot,dite_eq_left b]
  exact b.choose_spec.unique h (right_mem_Icc.mpr h.time.le)

#print axioms Launch.profile
#print axioms Launch.unique
#print axioms Launch.shot
end PC3461.Match
end
