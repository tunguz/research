import AtlasForms

/- Smoothness on the entire chart, jointly in position and velocity. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

variable {a : Space} {s : ℝ} {x : E}

theorem positive_iff (p : Disk.Base) : 0 < Disk.t p ↔ p ≠ 0 := by
  constructor
  · rintro h rfl
    simp [Disk.t] at h
  · intro h
    by_contra! nn
    unfold Disk.t at nn
    exact h (Prod.ext (by nlinarith [sq_nonneg p.2] : p.1 = 0)
      (by nlinarith [sq_nonneg p.1] : p.2 = 0))

theorem t_cont : Continuous (fun x => Disk.t (plane x)) := by
  have cp := plane_smooth.continuous
  unfold Disk.t
  fun_prop

theorem Filling.smooth (d : Filling a s) (ha : Twisted a) (hs : s^2=1) (hx : x ∈ dom)
    (u : E) : ContDiffAt ℝ ∞ (fun p : E × E => d.field p.1 p.2) (x,u) := by
  by_cases h : plane x = 0
  · exact (d.center h u).contDiffAt
  have p := (positive_iff _).mpr h
  let z := fun y : E × E => Disk.point s (Disk.t (plane y.1))
  let y := fun q : E × E => Disk.dx s (plane q.1) (vel q.2)
  let k := fun q : E × E => Disk.axisVel a s (plane q.1) (vel q.2)
  let o : E × E := (x,u)
  have cp := plane_smooth
  have cv := vel_smooth
  have hz : z o ∈ J := Disk.maps' hs (show Disk.t (plane x) ∈ Disk.inside from ⟨p,hx.1⟩)
  have cz : ContDiffAt ℝ ∞ z o := by unfold z Disk.point line Disk.t; fun_prop
  have cy : ContDiffAt ℝ ∞ y o := by unfold y Disk.dx Disk.r; fun_prop
  have ck (i) : ContDiffAt ℝ ∞ (fun q => k q i) o := by
    have ct : ContDiffAt ℝ ∞ (fun q : E × E => Disk.t (plane q.1)) o := by
      unfold Disk.t; fun_prop
    have cj : ContDiffAt ℝ ∞ (fun q : E × E => Disk.j (plane q.1) (vel q.2)) o := by
      unfold Disk.j; fun_prop
    exact ((cj.div ct p.ne').mul contDiffAt_const).add ((cv.snd.snd.comp
      (contDiff_snd (𝕜:=ℝ))).contDiffAt.mul contDiffAt_const)
  have pull {G : ℝ → ℝ} (cg : ContDiffOn ℝ ∞ G I) :
      ContDiffAt ℝ ∞ (fun q => G (z q)) o :=
    (cg.contDiffAt (Icc_mem_nhds hz.1 hz.2)).comp o cz
  have hg := pull a.model.cg
  have hp := pull a.model.cp
  have hq := pull a.model.cq
  have hw := pull ha.smooth
  have pg := a.model.pg _ (Ioo_subset_Icc_self hz)
  have pp := a.model.pp _ (Ioo_subset_Icc_self hz)
  have pq := a.model.pq _ hz
  have cr : ContDiffAt ℝ ∞ (fun q : E × E => r q.1) o := by fun_prop
  have cs : ContDiffAt ℝ ∞ (fun q : E × E => r q.2) o := by fun_prop
  have cd : ContDiffAt ℝ ∞ (fun q : E × E => v q.2) o := by fun_prop
  have rest := ((hg.div hq pq.ne').mul (cy.pow 2)).add
    ((hq.div (hg.mul hp) (mul_pos pg pp).ne').mul ((ck 1).pow 2))
  have f : ContDiffAt ℝ ∞ (fun q : E × E => Disk.warped a (z q) (y q) (k q)
      (r q.1) (v q.2) (r q.2)) o :=
    ((hg.mul (((cr.mul cd).pow 2).neg.add ((contDiffAt_const.mul cd).mul cs))).add rest).add
      (hp.mul ((((ck 0).add (hw.mul (ck 1))).add (cr.mul cd)).pow 2))
  apply f.congr_of_eventuallyEq
  have e : ContinuousAt (fun q : E × E => Disk.t (plane q.1)) o :=
    (t_cont.comp continuous_fst).continuousAt
  filter_upwards [e.eventually (lt_mem_nhds p)] with q hq'
  exact ite_eq_right (show Disk.t (plane q.1) ≠ 0 from (show 0 < Disk.t (plane q.1) from hq').ne')

#print axioms Filling.smooth
end PC3461.Atlas
end
