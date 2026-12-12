import AtlasSmooth
import HopfPolar

/- Smooth changes of coordinates in the other direction. There is
no choice of a global argument function involved in these changes. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace PC3461.Atlas
open Global AdSGeometry

def ang (a : Space) (x : E) := Global.point (X x) (phase a x)

def wrap (a : Space) (s ψ : ℝ) (x : E) :=
  split (v x,r x,Disk.unpack s ψ (ang a x).val)

variable {a : Space} {s ψ χ : ℝ} {x : E} {n : ℕ} [NeZero n]

theorem ang_smooth (a : Space) (hx : x ∈ band) :
    ContDiffAt ℝ ∞ (fun y => (ang a y).val) x := by
  open Hopf in
    have h (d t : E → ℝ) (cd : ContDiffAt ℝ ∞ d x) (ct : ContDiffAt ℝ ∞ t x)
        (pos : 0 < d x) : ContDiffAt ℝ ∞ (fun w => component (d w) (t w)) x := by
      change ContDiffAt ℝ ∞ (fun w => Complex.ofRealCLM (Real.sqrt (d w)) *
        Complex.exp (Complex.ofRealCLM (t w)*Complex.I)) x
      fun_prop (disch := positivity)
    apply ((h d₁ (left a) (by unfold d₁; fun_prop) (by fun_prop) (depths hx).1).prodMk
      (h d₂ (right a) (by unfold d₂; fun_prop) (by fun_prop)
        (depths hx).2)).congr_of_eventuallyEq
    filter_upwards [band_open.eventually_mem hx] with y hy
    exact point_val (Ioo_subset_Icc_self hy) _

theorem wrap_smooth (hx : x ∈ band) (h : ang a x ∈ Disk.range s ψ) :
    ContDiffAt ℝ ∞ (wrap a s ψ) x := by
  have hc := (Disk.smooth_unpack h).comp x (ang_smooth a hx)
  have split_smooth : ContDiff ℝ ∞ split := by unfold split; fun_prop
  exact split_smooth.contDiffAt.comp x
    (v.contDiff.contDiffAt.prodMk (r.contDiff.contDiffAt.prodMk hc))

theorem wrap_rep (q : (ZMod n)ˣ) (h : ang a x ∈ Disk.range s ψ) :
    wrap a s ψ x ∈ dom ∧ project q s ψ (wrap a s ψ x) = projection a q x := by
  obtain ⟨h1,h2⟩ := Disk.inverse h
  exact ⟨h1,congrArg (fun z => (v x,r x,orbit q z)) h2⟩

theorem wrap_near (q : (ZMod n)ˣ) (hx : x ∈ band) (h : ang a x ∈ Disk.range s ψ) :
    ∀ᶠ y in 𝓝 x, wrap a s ψ y ∈ dom ∧ project q s ψ (wrap a s ψ y) = projection a q y := by
  have c : ContinuousAt (ang a) x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    (ang_smooth a hx).continuousAt
  exact (c.eventually ((Disk.chart s ψ).open_target.eventually_mem h)).mono (fun _ hy =>
    wrap_rep q hy)

theorem ang_reg (ha : Twisted a) (hs : s^2=1) (χ ψ : ℝ) (hx : x ∈ dom) :
    ang a (reg a s χ ψ x) = sphere s ψ x := by
  unfold ang reg
  rw [Disk.lift_eq _ hs,pack_X,phase_pack ha,Disk.point_embed hs _ _ hx]
  rfl

theorem wrap_reg (ha : Twisted a) (hs : s^2=1) (χ ψ : ℝ) (hx : x ∈ dom) :
    wrap a s ψ (reg a s χ ψ x) = x := by
  rw [wrap,ang_reg ha hs χ ψ hx]
  have e : Disk.unpack s ψ (sphere s ψ x).val = sector x := (Disk.chart s ψ).left_inv hx
  rw [e]
  rfl

theorem dreg_bij (ha : Twisted a) (hs : s^2=1) (ψ : ℝ) (hx : x ∈ dom)
    (p : 0 < Disk.t (plane x)) (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    Function.Bijective (D (reg a s χ ψ) x) := by
  have hi := reg_band a hs χ ψ hx p
  have ht : ang a (reg a s χ ψ x) ∈ Disk.range s ψ := by
    rw [ang_reg ha hs χ ψ hx]
    exact (Disk.chart s ψ).map_source hx
  have d := ((wrap_smooth hi ht).differentiableAt (by simp)).hasFDerivAt.comp x
    ((reg_smooth a s ψ h).differentiableAt (by simp)).hasFDerivAt
  have c : (wrap a s ψ ∘ reg a s χ ψ) =ᶠ[𝓝 x] id :=
    (opened.eventually_mem hx).mono (fun _ hy => wrap_reg ha hs χ ψ hy)
  have e := d.unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq c)
  have inj : Function.Injective (D (reg a s χ ψ) x) := by
    intro u w eq
    have l := DFunLike.congr_fun e u
    have t := DFunLike.congr_fun e w
    exact l.symm.trans ((congrArg (D (wrap a s ψ) (reg a s χ ψ x)) eq).trans t)
  exact ⟨inj,LinearMap.surjective_of_injective
    (f := (D (reg a s χ ψ) x).toLinearMap) inj⟩

#print axioms ang_smooth
#print axioms wrap_smooth
#print axioms wrap_near
#print axioms dreg_bij
end PC3461.Atlas
end
