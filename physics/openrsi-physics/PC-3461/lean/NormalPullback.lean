import NormalChange

/- Pullback of the fields along the normal-coordinate maps and the
compatibility of their derivatives with every angular translation
between arbitrary chart centers. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Field.MetricAtlas
open LensTorus PC3461.Action PC3461.Geodesic
attribute [local instance] iD iD' iM iM' iT iT'

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

theorem localMetric (a : MetricAtlas H) (p : H) : LocalMetric (a.g p) (a.coord p).source :=
  ⟨(a.coord p).open_source,a.at_zero p,a.smooth_g p,a.sym p,a.positive p⟩

structure Coordinates (a : MetricAtlas H) where
  φ : H → Action.Chart T
  valid : ∀ p, Change (a.g p) (a.coord p).source (φ p)

namespace Coordinates
variable {a : MetricAtlas H} (c : Coordinates a)
def chart (p : H) := (c.φ p).trans (a.coord p)
def G (p : H) (x : T) : MetricForm :=
  (((a.g p (c.φ p x)).comp (Jac (c.φ p) x)).flip.comp (Jac (c.φ p) x)).flip
def B (p : H) (x : T) : Dual := (a.h p (c.φ p x)).comp (Jac (c.φ p) x)

theorem at_zero (p : H) : 0 ∈ (c.chart p).source :=
  ⟨(c.valid p).zero,(c.valid p).range (c.valid p).zero⟩

theorem point (p : H) : c.chart p 0=p := by
  change a.coord p (c.φ p 0)=p
  rw [(c.valid p).center,a.point]

theorem G_eval (p : H) (x v w : T) :
    c.G p x v w=a.g p (c.φ p x) (Jac (c.φ p) x v) (Jac (c.φ p) x w) := rfl
theorem B_eval (p : H) (x v : T) : c.B p x v=a.h p (c.φ p x) (Jac (c.φ p) x v) := rfl

theorem smooth_G (p : H) (x : T) (hx : x ∈ (c.chart p).source) :
    ContDiffAt ℝ ∞ (c.G p) x := by
  have m := (c.valid p).smooth _ hx.1
  have n : ContDiffAt ℝ ∞ (Jac (c.φ p)) x := m.fderiv_right (by simp)
  have h := (a.smooth_g p _ hx.2).comp x m
  have f : ContDiff ℝ ∞ (fun q : MetricForm => q.flip) := by
    let A : MetricForm →L[ℝ] MetricForm :=
      (ContinuousLinearMap.flipₗᵢ ℝ T T ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    exact A.contDiff
  exact f.contDiffAt.comp x ((f.contDiffAt.comp x (h.clm_comp n)).clm_comp n)

theorem smooth_B (p : H) (x : T) (hx : x ∈ (c.chart p).source) :
    ContDiffAt ℝ ∞ (c.B p) x := by
  have m := (c.valid p).smooth _ hx.1
  have n : ContDiffAt ℝ ∞ (Jac (c.φ p)) x := m.fderiv_right (by simp)
  exact ((a.smooth_h p _ hx.2).comp x m).clm_comp n

theorem smooth_shift (p q : H) (x : Plane × T) (hx : x.2 ∈ (c.chart p).source)
    (ht : LensLattice.reduce x.1 +ᵥ c.chart p x.2 ∈ (c.chart q).target) :
    ContDiffAt ℝ ∞ (fun z : Plane × T =>
      transition (c.chart p) (c.chart q) (LensLattice.reduce z.1) z.2) x := by
  have m : ContDiffAt ℝ ∞ (fun y : Plane × T => (y.1,c.φ p y.2)) x :=
    contDiffAt_fst.prodMk (((c.valid p).smooth _ hx.1).comp x contDiffAt_snd)
  have n := (a.smooth p q (x.1,c.φ p x.2) hx.2 ht.1).comp
    (f:=fun y : Plane × T => (y.1,c.φ p y.2)) x m
  have k := ((c.valid q).reverse _ ht.2).comp (f:=fun z : Plane × T =>
    transition (a.coord p) (a.coord q) (LensLattice.reduce z.1) (c.φ p z.2)) x n
  exact k

theorem shift_D (p q : H) (t : Torus) (x : T) (hx : x ∈ (c.chart p).source)
    (ht : t +ᵥ c.chart p x ∈ (c.chart q).target) (v : T) :
    let F := transition (c.chart p) (c.chart q) t
    let f := transition (a.coord p) (a.coord q) t
    Jac (c.φ q) (F x) (Jac F x v) = Jac f (c.φ p x) (Jac (c.φ p) x v) := by
  obtain ⟨w,rfl⟩ := LensLattice.surjective t
  let F := transition (c.chart p) (c.chart q) (LensLattice.reduce w)
  let f := transition (a.coord p) (a.coord q) (LensLattice.reduce w)
  have b : DifferentiableAt ℝ F x :=
    ((c.smooth_shift p q (w,x) hx ht).comp (f:=fun y => (w,y)) x
      (by fun_prop)).differentiableAt (by simp)
  have d : DifferentiableAt ℝ f (c.φ p x) :=
    ((a.smooth p q (w,c.φ p x) hx.2 ht.1).comp (f:=fun y => (w,y)) (c.φ p x)
      (by fun_prop)).differentiableAt (by simp)
  have v₁ := ((c.valid p).smooth x hx.1).differentiableAt (by simp)
  have v₂ := ((c.valid q).smooth (F x) ((c.φ q).map_target ht.2)).differentiableAt (by simp)
  have r : f (c.φ p x) ∈ (c.φ q).target := ht.2
  have e : c.φ q ∘ F =ᶠ[𝓝 x] f ∘ c.φ p := by
    filter_upwards [(d.comp x v₁).continuousAt.eventually ((c.φ q).open_target.eventually_mem r)]
      with y hy
    exact (c.φ q).right_inv hy
  have z := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ v₂ b,fderiv_comp _ d v₁] at z
  exact DFunLike.congr_fun z v

#print axioms smooth_G
#print axioms smooth_B
#print axioms smooth_shift
#print axioms shift_D
end Coordinates
end PC3461.Field.MetricAtlas
end
