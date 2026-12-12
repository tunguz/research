import ActionNormal

/- On a connected space, an isometry fixing a point with identity
derivative fixes a whole normal chart. This property propagates
across its boundary by continuity of the derivative in the next
chart. Effectivity therefore makes the isotropy faithful. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {p : H} {s t : Torus}

theorem Normal.fixes (a : Normal p) (ht : t +ᵥ p=p) (h : ∀ x, R a.chart t x=x) :
    ∀ᶠ z in 𝓝 p, t +ᵥ z=z := by
  filter_upwards [a.chart.open_target.eventually_mem a.here] with z hz
  have e := a.radial t ht _ (a.chart.map_target hz)
  rwa [h,a.chart.right_inv hz] at e

theorem Normal.R_id (a : Normal p) (ht : t +ᵥ p=p)
    (h : ∃ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 y, t +ᵥ z=z) : R a.chart t = ContinuousLinearMap.id ℝ T := by
  have c : ContinuousAt (fderiv ℝ (move a.chart t)) (a.chart.symm p) := by
    rw [a.zero]
    exact (a.near ht).continuousAt_fderiv one_ne_zero
  have d := c.tendsto.comp (a.chart.symm.continuousAt a.here).tendsto
  rw [a.zero] at d
  refine tendsto_nhds_unique_of_frequently_eq d tendsto_const_nhds ?_
  apply h.mp
  filter_upwards [a.chart.open_target.eventually_mem a.here] with y hy e
  have cy := (a.chart.continuousAt (a.chart.map_target hy)).tendsto
  rw [a.chart.right_inv hy] at cy
  have eq : move a.chart t =ᶠ[𝓝 (a.chart.symm y)] id := by
    filter_upwards [cy.eventually e,a.chart.open_source.eventually_mem (a.chart.map_target hy)]
      with z hz hs
    rw [move,hz,a.chart.left_inv hs]
    rfl
  exact eq.fderiv_eq.trans (fderiv_id)

variable [T2Space H] [PreconnectedSpace H] [ContinuousVAdd Torus H]

namespace Geometry
variable (g : Geometry H)
include g

theorem faithful (a : Normal p) (ht : t +ᵥ p=p) (h : ∀ x, R a.chart t x=x) : t=0 := by
  let S := {y : H | ∀ᶠ z in 𝓝 y, t +ᵥ z=z}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hy =>
    (show ∀ᶠ z in 𝓝 _, t +ᵥ z=z from hy).eventually_nhds
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro y hy
    have e := mem_closure_iff_frequently.mp hy
    have u : t +ᵥ y=y := tendsto_nhds_unique_of_frequently_eq
      (continuousAt_const.vadd continuousAt_id).tendsto tendsto_id
      (e.mono fun z hz => (show ∀ᶠ v in 𝓝 z, t +ᵥ v=v from hz).self_of_nhds)
    exact (g.chart y).fixes u (fun x => by rw [(g.chart y).R_id u e]; rfl)
  have all := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨p,a.fixes ht h⟩
  apply g.effective
  intro y
  exact (show ∀ᶠ z in 𝓝 y, t +ᵥ z=z from (show y ∈ S by rw [all]; trivial)).self_of_nhds

theorem separate (a : Normal p) (hs : s +ᵥ p=p) (ht : t +ᵥ p=p)
    (h : ∀ x, R a.chart s x = R a.chart t x) : s=t := by
  have n : -s +ᵥ p=p := by simpa only [hs] using neg_vadd_vadd s p
  have e : -s+t=0 := by
    apply g.faithful a (by rw [add_vadd,ht,n])
    intro x
    rw [a.R_add n ht,← h,← a.R_add n hs,neg_add_cancel,a.R_zero]
  exact neg_add_eq_zero.mp e

theorem free_of_fixed (p : H) : ∃ t : Torus, t +ᵥ p ≠ p := by
  by_contra! h
  let a := g.chart p
  exact no_fixed (R a.chart) a.R_zero (fun t u => a.R_add (h t) (h u))
    (fun t => g.faithful a (h t))

#print axioms faithful
#print axioms separate
#print axioms free_of_fixed
end Geometry
end PC3461.Action
end
