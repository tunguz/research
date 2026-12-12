import RicciPolar

/- The axis argument for the Einstein equation uses the actual metric
in the solid-torus coordinates and an invertible punctured-chart differential. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Ricci
open AdSGeometry AdSNormal AdSJet LensBoost
attribute [local instance] iF iF' iG iG'
attribute [local instance] i₁ i₁' i₂ i₂'

open Global Atlas
variable {a : Space} {x : E} {s : ℝ} (d : Filling a s)

theorem disk_smooth (fa : Full a) (ha : Twisted a) (hs : s^2 = 1) (hx : x ∈ dom) :
    Smooth (asChart d.field) x := by
  apply smooth_of_components
  intro u w
  have cd (z : E) : ContDiffAt ℝ 2 (fun y => d.field y z) x :=
    ((d.smooth ha hs hx z).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).comp x
      (f:=fun y => (y,z)) (contDiffAt_id.prodMk contDiffAt_const)
  apply ((((cd (u+w)).sub (cd u)).sub (cd w)).div_const 2).congr_of_eventuallyEq
  filter_upwards [opened.eventually_mem hx] with y hy
  exact polarized (g:=d.field) (d.signature fa ha hs hy) u w

theorem disk_pull (fa : Full a) (ha : Twisted a) (hs : s^2 = 1) (hx : x ∈ dom)
    (hz : 0 < Disk.t (plane x)) {χ : ℝ} (sl : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    Pull (asChart d.field) a.chart (reg a s χ 0) x := by
  refine ⟨(reg_smooth a s 0 sl).of_le (by simp),dreg_bij ha hs 0 hx hz sl,?_⟩
  have cs : Continuous (fun y => Disk.moved χ (plane y)) := by
    change Continuous (fun y => (Complex.ofRealCLM (ξ y)+Complex.ofRealCLM (θ y)*Complex.I) *
      Disk.cis (-χ))
    fun_prop
  filter_upwards [opened.eventually_mem hx,t_cont.continuousAt.eventually (lt_mem_nhds hz),
    cs.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem sl)] with y hy yp ys
  intro u w
  have p := polarized (g:=d.field) (d.signature fa ha hs hy)
  have m := d.regular fa hs 0 hy yp ys
  rw [p,m,m,m]
  simp only [map_add,LinearMap.add_apply]
  rw [fa.sym (reg_band a hs χ 0 hy yp) (D (reg a s χ 0) y w) (D (reg a s χ 0) y u)]
  ring

theorem disk_extension (fa : Full a) (ha : Twisted a)
    (e : ∀ y ∈ band, Einstein a.chart y) (hs : s^2 = 1) (hx : x ∈ dom) :
    Einstein (asChart d.field) x := by
  apply extend (disk_smooth d fa ha hs hx) (polar_invertible (d.signature fa ha hs hx))
  let q : (ZMod 1)ˣ := 1
  have fr := frequent ha ha (Homeomorph.refl (Spacetime q)) s 0 hx
  apply (fr.and_eventually (opened.eventually_mem hx)).mono
  intro y hy
  have h := hy.2
  have z := (Atlas.interior ha q hs 0 h).mp hy.1.1
  have sl := Disk.slit z
  have hi := reg_band a hs (Disk.cart (plane y)).arg 0 h z
  have nb := polar_invertible (g:=d.field) (d.signature fa ha hs h)
  exact ⟨nb,(disk_pull d fa ha hs h z sl).einstein (disk_smooth d fa ha hs h) nb
    (fa _ hi) (e _ hi)⟩

#print axioms disk_smooth
#print axioms disk_pull
#print axioms disk_extension
end PC3461.Ricci
end
