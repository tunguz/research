import PairResult

/- Positivity and smoothness of the horizon data in their own charts.
The recovered one-form on a central circle is the disk value, in
particular with no singular angular term left over. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

variable {a : Space} {s : ℝ} {x : T} (A : Atlas.Filling a s)

theorem end_field (h : Disk.t (plane x) < A.ε) (R V S : ℝ) (u : T) :
    A.field (0,R,x) (V,S,u) = A.data.spacetime (plane x) u R V S :=
  A.near (x:=(0,R,x)) h _

theorem end_warp (h : Disk.t (plane x) < A.ε) : warp A.field x = A.data.G (Disk.t (plane x)) := by
  rw [warp,end_field A h]
  simp [Disk.Form.spacetime,Disk.Form.block,Disk.Form.eta,Disk.norm2,Disk.j]

theorem axis (h : plane x = 0) (u : T) : metric A.field x u = A.data.metric 0 u ∧
    warp A.field x = A.data.G 0 ∧ form A.field x u = A.data.one 0 u := by
  have lt : Disk.t (plane x) < A.ε := by simpa [h,Disk.t] using A.pos
  have m : metric A.field x u = A.data.metric 0 u := by
    rw [metric,end_field A lt,h]
    simp [Disk.Form.spacetime,Disk.Form.metric]
  have g := end_warp A lt
  rw [h,show Disk.t 0 = 0 by norm_num [Disk.t]] at g
  have delta : fderiv ℝ (warp A.field) x u = 0 := by
    have ne : warp A.field =ᶠ[𝓝 x] (fun y => A.data.G (Disk.t (plane y))) :=
      ((Atlas.t_cont.comp Cone.inc.continuous).continuousAt.eventually
        (gt_mem_nhds lt)).mono (fun _ hy => end_warp A hy)
    have cx : X x = 0 := congrArg Prod.fst h
    have cy : Y x = 0 := congrArg Prod.snd h
    have d : HasFDerivAt (fun y => Disk.t (plane y)) (0 : T →L[ℝ] ℝ) x := by
      have e := (X.hasFDerivAt (x:=x) |>.pow 2).add (Y.hasFDerivAt (x:=x) |>.pow 2)
      simpa [cx,cy] using! e
    have c : DifferentiableAt ℝ A.data.G (Disk.t (plane x)) := by
      simpa only [h,show Disk.t 0 = 0 by norm_num [Disk.t]] using A.good.ag.differentiableAt
    rw [ne.fderiv_eq]
    exact DFunLike.congr_fun (c.hasFDerivAt.comp x d).fderiv u |>.trans (map_zero (fderiv ℝ A.data.G (Disk.t (plane x))))
  refine ⟨m,g,?_⟩
  rw [form,g,delta,mixed,end_field A lt,end_field A lt,m,h]
  simp [Disk.Form.one,Disk.Form.spacetime,Disk.Form.metric,Disk.Form.eta,Disk.Form.block,
    Disk.j,Disk.r,Disk.t,Disk.norm2]
  ring

theorem positive_metric (fa : Full a) (ha : Twisted a) (hs : s^2=1) (hx : x ∈ solid)
    (u : T) (hu : u ≠ 0) : 0 < metric A.field x u := by
  by_cases h : plane x = 0
  · rw [(axis A h u).1]
    exact A.good.positive u hu
  have p := (Atlas.positive_iff _).mpr h
  have ht := Disk.slit p
  have h' : Cone.inc x ∈ Atlas.dom := hx
  have hz := Atlas.reg_band a hs (Disk.cart (plane x)).arg 0 h' p
  have bij := Atlas.dreg_bij ha hs 0 h' p ht
  have inc : Cone.inc u ≠ 0 := fun e => hu (congrArg Cone.tail e)
  have hn := fun eq => inc (bij.1 (Eq.trans eq (map_zero _).symm))
  change 0 < A.field (Cone.inc x) (Cone.inc u)
  rw [A.regular fa hs 0 h' p ht]
  apply (fa.reg hz).vp _ _ hn
  rw [Atlas.dreg a s 0 ht]
  exact ⟨rfl,rfl⟩

theorem warp_pos (hs : s^2=1) (hx : x ∈ solid) :
    0 < warp A.field x := by
  by_cases h : plane x = 0
  · rw [(axis A h 0).2.1]
    exact A.good.g
  have p := (Atlas.positive_iff _).mpr h
  have h2 := Disk.maps' hs (show Disk.t (plane x) ∈ Disk.inside from ⟨p,hx.1⟩)
  have eq : warp A.field x = a.G (Disk.point s (Disk.t (plane x))) := by
    change A.field (0,0,x) (1,1,0)/2 = _
    have dx : Atlas.plane (0,0,x) = plane x := rfl
    simp [Atlas.Filling.field,dx,p.ne',Disk.warped,Disk.rest,Disk.dx,Disk.shear,Disk.axisVel,
      Disk.angle,Disk.r,Disk.j,show Atlas.vel (1,1,0)=0 from rfl,show r (0,0,x)=0 from rfl,
      show v (1,1,0)=1 from rfl,show r (1,1,0)=1 from rfl]
  rw [eq]
  exact a.model.pg _ (Ioo_subset_Icc_self h2)

theorem smooth (ha : Twisted a) (hs : s^2=1) (hx : x ∈ solid) (u : T) :
    ContDiffAt ℝ ∞ (fun p : T × T => metric A.field p.1 p.2) (x,u) ∧
    ContDiffAt ℝ ∞ (fun p : T × T => form A.field p.1 p.2) (x,u) := by
  have fill (R : ℝ) (P : T → E) (cp : ContDiff ℝ ∞ P) :
      ContDiffAt ℝ ∞ (fun p : T × T => A.field (0,R,p.1) (P p.2)) (x,u) :=
    (A.smooth ha hs (show ((0,R,x):E) ∈ Atlas.dom from hx) (P u)).comp (x,u)
      (f := fun p : T × T => ((0,R,p.1),P p.2)) (by fun_prop)
  have m := fill 0 Cone.inc Cone.inc.contDiff
  have b := ((fill 1 (fun y => (1,0,y)) (by fun_prop)).sub
    (fill 1 (fun _ => (1,0,0)) contDiff_const)).sub m
  have d := warp_smooth A ha hs hx
  have dg := d.fderiv_right (m:=∞) (by simp)
  have e : ContDiffAt ℝ ∞ (fun p : T × T => fderiv ℝ (warp A.field) p.1 p.2) (x,u) :=
    (dg.comp (x,u) contDiffAt_fst).clm_apply contDiffAt_snd
  exact ⟨m,(((b.div_const 2).sub e).div (d.comp (x,u) contDiffAt_fst)
    (warp_pos A hs hx).ne')⟩

#print axioms smooth
#print axioms axis
#print axioms positive_metric
#print axioms warp_pos
end PC3461.Pair
end
