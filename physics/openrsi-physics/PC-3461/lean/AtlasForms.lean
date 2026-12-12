import AtlasCover

/- Every axis has an analytic germ and a globally defined polar
formula on the punctured solid torus. The resulting field does not
depend on arbitrary values assigned to a germ outside its domain. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

structure Filling (a : Space) (s : ℝ) where
  data : Disk.Form
  ε : ℝ
  pos : 0 < ε
  good : data.Good
  pull : ∀ z, Disk.t z ∈ Ioo 0 ε → Disk.Pulled a s data z

variable {a : Space} {s ψ χ : ℝ} {x : E}

theorem make (ha : Twisted a) (hs : s^2=1) : Nonempty (Filling a s) := by
  obtain ⟨d,ε,e,_,g,_,_,p,_⟩ := Disk.filling ha hs
  exact ⟨d,ε,e,g,p⟩

def resolve (ha : Twisted a) (hs : s^2=1) := Classical.choice (make ha hs)

def reg (a : Space) (s χ ψ : ℝ) (x : E) :=
  Disk.lift a s χ ψ (v x) (r x) (sector x)

theorem rep (ha : Twisted a) (hs : s^2 = 1) {m : ℕ} [NeZero m] (q : (ZMod m)ˣ)
    (χ ψ : ℝ) (hx : x ∈ dom) :
    projection a q (reg a s χ ψ x) = project q s ψ x :=
  Disk.represented ha hs q _ _ _ _ hx

theorem reg_band (a : Space) (hs : s^2=1) (χ ψ : ℝ) (hx : x ∈ dom)
    (hz : 0 < Disk.t (plane x)) : reg a s χ ψ x ∈ band :=
  Disk.band_lift a hs _ _ _ _ hx hz

theorem reg_smooth (a : Space) (s ψ : ℝ) (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (reg a s χ ψ) x := by
  have pp : ContDiffAt ℝ ∞ (fun z => Disk.phase χ (plane z)) x := by
    apply ContDiffAt.add _ contDiffAt_const
    apply (Disk.arg_smooth h).comp (f := fun z => Disk.moved χ (plane z))
    change ContDiffAt ℝ ∞ (fun z => (Complex.ofRealCLM (ξ z)+
        Complex.ofRealCLM (θ z)*Complex.I) * Disk.cis (-χ)) x
    fun_prop
  have aa (i) : ContDiffAt ℝ ∞ (fun z => Disk.angles a s χ ψ (sector z) i) x :=
    (pp.mul contDiffAt_const).add
      ((contDiffAt_const.add η.contDiff.contDiffAt).mul contDiffAt_const)
  have xx : ContDiffAt ℝ ∞ (fun z => Disk.point s (Disk.t (plane z))) x := by
    unfold Disk.point line Disk.t plane sector bundle
    fun_prop
  exact v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk (xx.prodMk ((aa 0).prodMk (aa 1))))

theorem dreg (a : Space) (s ψ : ℝ) (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) (u : E) :
    D (reg a s χ ψ) x u = Disk.speed a s (v u) (r u) (plane x) (vel u) :=
  (along ((reg_smooth a s ψ h).differentiableAt (by simp)) u).unique
    (Disk.velocity a s χ ψ (v x) (r x) (v u) (r u) (sector x) (vel u) h)

namespace Filling
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable (d : Filling a s)

def field (x u : E) : ℝ :=
  if Disk.t (plane x) = 0 then d.data.spacetime (plane x) (vel u) (r x) (v u) (r u)
  else Disk.warped a (Disk.point s (Disk.t (plane x))) (Disk.dx s (plane x) (vel u))
    (Disk.axisVel a s (plane x) (vel u)) (r x) (v u) (r u)

theorem near (hx : Disk.t (plane x) < d.ε) (u : E) :
    d.field x u = d.data.spacetime (plane x) (vel u) (r x) (v u) (r u) := by
  unfold field
  split
  · rfl
  · rename_i h
    exact ((d.pull _ ⟨lt_of_le_of_ne (Disk.tt _) (Ne.symm h),hx⟩).all _ _ _ _).symm

theorem center (hx : plane x = 0) (u : E) :
    AnalyticAt ℝ (fun p : E × E => d.field p.1 p.2) (x,u) := by
  let C := fun p : E × E => ((plane p.1,vel p.2),r p.1,v p.2,r p.2)
  have an : AnalyticAt ℝ C (x,u) := by
    change AnalyticAt ℝ (fun p : E × E => (((p.1.2.2.1,p.1.2.2.2.1),p.2.2.2),p.1.2.1,p.2.1,p.2.2.1)) (x,u)
    fun_prop
  have cn := d.good.full (vel u) (r x) (v u) (r u)
  rw [← hx] at cn
  have co : ContinuousAt (fun p : E × E => Disk.t (plane p.1)) (x,u) := by
    unfold Disk.t plane sector bundle
    fun_prop
  apply (cn.comp (f := C) an).congr
  filter_upwards [co.eventually (gt_mem_nhds (show Disk.t (plane x) < d.ε from
    by simpa [hx,Disk.t] using d.pos))] with p hp
  exact (d.near hp p.2).symm

theorem regular (fa : Full a) (hs : s^2=1) (ψ : ℝ) (hx : x ∈ dom)
    (hz : 0 < Disk.t (plane x)) (hc : Disk.moved χ (plane x) ∈ Complex.slitPlane) (u : E) :
    d.field x u = a.chart.g (reg a s χ ψ x) (D (reg a s χ ψ) x u) (D (reg a s χ ψ) x u) := by
  rw [field,ite_eq_right hz.ne',dreg a s ψ hc]
  exact (Disk.square fa (reg_band a hs χ ψ hx hz) (v u) (r u)
    (Disk.dx s (plane x) (vel u)) (Disk.axisVel a s (plane x) (vel u))).symm

end Filling
#print axioms make
#print axioms dreg
#print axioms Filling.center
#print axioms Filling.regular
end PC3461.Atlas
end
