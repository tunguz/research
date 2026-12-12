import PairFields

/- Three-dimensional coordinates in the solid tori. Restricting
the smooth spacetime change of coordinates also transfers the
one-form, including its radial logarithmic derivative. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Pair
open Global AdSGeometry

def solid : Set T := {x | Cone.inc x ∈ Atlas.dom}
def plane (x : T) := Atlas.plane (Cone.inc x)
def angularPoint (a : Space) (x : T) := Atlas.ang a (Cone.inc x)
def enter (a : Space) (s ψ : ℝ) (x : T) := Cone.tail (Atlas.wrap a s ψ (Cone.inc x))
def leave (a : Space) (s χ ψ : ℝ) (x : T) := Cone.tail (Atlas.reg a s χ ψ (Cone.inc x))

variable {m n : ℕ} [NeZero m] [NeZero n] {a b : Space} {s ψ t χ : ℝ}
    {x : T} {f : T → T} {q : (ZMod m)ˣ} {w : (ZMod n)ˣ}

def project (q : (ZMod m)ˣ) (s ψ : ℝ) (x : T) := (Atlas.project q s ψ (Cone.inc x)).2.2

theorem solid_open : IsOpen solid := Atlas.opened.preimage Cone.inc.continuous

theorem warp_smooth (A : Atlas.Filling a s) (ha : Twisted a) (hs : s^2=1)
    (hx : x ∈ solid) : ContDiffAt ℝ ∞ (warp A.field) x := by
  have d := A.smooth ha hs hx (1,1,0)
  exact (d.comp x (Cone.inc.contDiff.contDiffAt.prodMk contDiffAt_const)).div_const 2

theorem enter_smooth (hx : x ∈ dom) (h : angularPoint a x ∈ Disk.range s ψ) :
    ContDiffAt ℝ ∞ (enter a s ψ) x :=
  Cone.tail.contDiff.contDiffAt.comp x
    ((Atlas.wrap_smooth hx h).comp x Cone.inc.contDiff.contDiffAt)

theorem enter_rep (q : (ZMod m)ˣ) (h : angularPoint a x ∈ Disk.range s ψ) :
    enter a s ψ x ∈ solid ∧ project q s ψ (enter a s ψ x) = pi a q x := by
  obtain ⟨h0,e⟩ := Atlas.wrap_rep q h
  exact ⟨h0,congrArg (fun z => z.2.2) e⟩

theorem enter_near (hx : x ∈ dom) (h : angularPoint a x ∈ Disk.range s ψ) :
    ∀ᶠ y in 𝓝 x, y ∈ dom ∧ angularPoint a y ∈ Disk.range s ψ := by
  have c : ContinuousAt (Atlas.ang a) (Cone.inc x) :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (Atlas.ang_smooth a hx).continuousAt
  exact (opened.eventually_mem hx).and ((c.comp Cone.inc.continuous.continuousAt).eventually
    ((Disk.chart s ψ).open_target.eventually_mem h))

theorem enter_pull (A : Atlas.Filling a s) (fa : Full a) (ha : Twisted a)
    (hs : s^2=1) (hx : x ∈ dom) (h : angularPoint a x ∈ Disk.range s ψ) :
    EqAt (chart a) A.field (enter a s ψ) x := by
  have d := (enter_smooth hx h).differentiableAt (by simp)
  apply Transfer.eqAt _ d (warp_smooth A ha hs (enter_rep (1 : (ZMod 1)ˣ) h).1
    |>.differentiableAt (by simp))
  filter_upwards [enter_near hx h] with y hy
  intro R u
  have h1 : ((0,R,y):E) ∈ band := hy.1
  have h2 : Atlas.ang a (0,R,y) ∈ Disk.range s ψ := hy.2
  have d' := (enter_smooth hy.1 hy.2).differentiableAt (by simp)
  have e := Atlas.wrap_pull A fa ha hs h1 h2 u
  have dx : Atlas.wrap a s ψ = extend (enter a s ψ) := rfl
  rw [dx,dext (x := (0,R,y)) d'] at e
  exact e

theorem leave_smooth (a : Space) (s ψ : ℝ) (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (leave a s χ ψ) x :=
  Cone.tail.contDiff.contDiffAt.comp x
    ((Atlas.reg_smooth a s ψ h).comp x Cone.inc.contDiff.contDiffAt)

theorem leave_rep (ha : Twisted a) (q : (ZMod m)ˣ) (hs : s^2=1) (χ ψ : ℝ) (hx : x ∈ solid) :
    pi a q (leave a s χ ψ x) = project q s ψ x :=
  congrArg (fun z => z.2.2) (Atlas.rep ha hs q χ ψ hx)

theorem leave_near (hx : x ∈ solid) (p : 0 < Disk.t (plane x))
    (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    ∀ᶠ y in 𝓝 x, y ∈ solid ∧ 0 < Disk.t (plane y) ∧ Disk.moved χ (plane y) ∈ Complex.slitPlane := by
  have t := Atlas.t_cont.comp Cone.inc.continuous
  have d : Continuous (fun z => Disk.moved χ (plane z)) := by
    have cp : Continuous plane := Atlas.plane_smooth.continuous.comp Cone.inc.continuous
    unfold Disk.moved Disk.cart
    fun_prop
  exact (solid_open.eventually_mem hx).and ((t.continuousAt.eventually (lt_mem_nhds p)).and
    (d.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem h)))

theorem leave_pull (A : Atlas.Filling a s) (fa : Full a) (hs : s^2=1) (ψ : ℝ)
    (hx : x ∈ solid) (p : 0 < Disk.t (plane x)) (h : Disk.moved χ (plane x) ∈ Complex.slitPlane) :
    EqAt A.field (chart a) (leave a s χ ψ) x := by
  have df := (leave_smooth a s ψ h).differentiableAt (by simp)
  have hr : leave a s χ ψ x ∈ dom := Atlas.reg_band a hs χ ψ hx p
  apply Transfer.eqAt _ df (chart_diff fa hr).differentiableAt
  filter_upwards [leave_near hx p h] with y hy
  intro R u
  have h1 : ((0,R,y):E) ∈ Atlas.dom := hy.1
  have e := A.regular fa hs ψ h1 hy.2.1 hy.2.2 u
  have d' := (leave_smooth a s ψ hy.2.2).differentiableAt (by simp)
  have dx : Atlas.reg a s χ ψ = extend (leave a s χ ψ) := rfl
  rw [dx,dext (x := (0,R,y)) d'] at e
  exact e

#print axioms enter_pull
#print axioms leave_pull
#print axioms warp_smooth
end PC3461.Pair
end
