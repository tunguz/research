import ActionRotation

/- Geometric input at a point. The angular action is expressed in
orthonormal normal coordinates and in real torus parameters.
Only C¹ regularity is needed here. The isotropy is linear in normal
coordinates because a radial geodesic is fixed by its initial velocity.
No stabilizer, slice, orbit dimension or quotient type is stipulated. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace PC3461.Action
open LensTorus

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
abbrev Chart (H : Type*) [TopologicalSpace H] := OpenPartialHomeomorph T H

def move (c : Chart H) (t : Torus) (u : T) := c.symm (t +ᵥ c u)
def joint (c : Chart H) (w : Plane × T) := move c (LensLattice.reduce w.1) w.2
def R (c : Chart H) (t : Torus) : Endo := fderiv ℝ (move c t) 0
def orbit (c : Chart H) (w : Plane) := joint c (w,0)
def velocity (c : Chart H) := fderiv ℝ (orbit c) 0

structure Normal (p : H) where
  chart : Chart H
  at_zero : (0:T) ∈ chart.source
  center : chart 0 = p
  smooth : ∀ (t : Plane) (u : T), u ∈ chart.source → LensLattice.reduce t +ᵥ chart u ∈ chart.target →
    ContDiffAt ℝ 1 (joint chart) (t,u)
  metric : ∀ t : Torus, t +ᵥ p = p → ∀ u v, dot (R chart t u) (R chart t v) = dot u v
  radial : ∀ t : Torus, t +ᵥ p = p → ∀ u ∈ chart.source, t +ᵥ chart u = chart (R chart t u)

def Oriented {p : H} (a : Normal p) := ∀ t : Torus, t +ᵥ p=p → Special (R a.chart t)

structure Geometry (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  chart : ∀ p : H, Normal p
  effective : ∀ t : Torus, (∀ y : H, t +ᵥ y=y) → t=0

namespace Normal
variable {p : H} (a : Normal p) {s t : Torus} {z : T}

theorem here : p ∈ a.chart.target := by
  simpa only [a.center] using a.chart.map_source a.at_zero

theorem zero : a.chart.symm p = 0 := by
  simpa only [a.center] using a.chart.left_inv a.at_zero

theorem move_zero (z : T) (hz : z ∈ a.chart.source) : move a.chart 0 z = z := by
  rw [move,zero_vadd,a.chart.left_inv hz]

theorem fix (ht : t +ᵥ p = p) : move a.chart t 0 = 0 := by
  rw [move,a.center,ht,a.zero]

theorem R_zero (u : T) : R a.chart 0 u = u := by
  have h : move a.chart 0 =ᶠ[𝓝 0] id := by
    filter_upwards [a.chart.open_source.eventually_mem a.at_zero] with z hz using a.move_zero z hz
  rw [R,h.fderiv_eq,fderiv_id]
  rfl

theorem derivative (e : z ∈ a.chart.source) (h : t +ᵥ a.chart z ∈ a.chart.target) :
    ContDiffAt ℝ 1 (move a.chart t) z := by
  obtain ⟨w,rfl⟩ := LensLattice.surjective t
  exact (a.smooth w z e h).comp (f:=fun y => (w,y)) z (by fun_prop)

theorem near (ht : t +ᵥ p = p) : ContDiffAt ℝ 1 (move a.chart t) 0 :=
  a.derivative a.at_zero (by rw [a.center,ht]; exact a.here)

theorem smooth_zero : ContDiffAt ℝ 1 (joint a.chart) 0 :=
  a.smooth 0 0 a.at_zero (by rw [map_zero,zero_vadd,a.center]; exact a.here)
theorem orbit_smooth : ContDiffAt ℝ 1 (orbit a.chart) 0 :=
  a.smooth_zero.comp (f:=fun z => (z,(0:T))) 0 (by fun_prop)
theorem dorbit : HasFDerivAt (orbit a.chart) (velocity a.chart) 0 :=
  (a.orbit_smooth.differentiableAt one_ne_zero).hasFDerivAt

variable [ContinuousVAdd Torus H]
theorem hits (ht : t +ᵥ p = p) :
    ∀ᶠ z in 𝓝 (0:T), t +ᵥ a.chart z ∈ a.chart.target := by
  have c : ContinuousAt (fun z => t +ᵥ a.chart z) 0 :=
    continuousAt_const.vadd (a.chart.continuousAt a.at_zero)
  apply c.eventually (a.chart.open_target.eventually_mem _)
  dsimp
  rw [a.center,ht]
  exact a.here

theorem R_add (hs : s +ᵥ p = p) (ht : t +ᵥ p = p) (z : T) :
    R a.chart (s+t) z = R a.chart s (R a.chart t z) := by
  have e : move a.chart (s+t) =ᶠ[𝓝 0] move a.chart s ∘ move a.chart t := by
    filter_upwards [a.hits ht] with y hy
    rw [Function.comp_apply,move,move,move,a.chart.right_inv hy,add_vadd]
  have h : DifferentiableAt ℝ (move a.chart s) (move a.chart t 0) := by
    rw [a.fix ht]
    exact (a.near hs).differentiableAt one_ne_zero
  rw [R,e.fderiv_eq,fderiv_comp _ h ((a.near ht).differentiableAt one_ne_zero),a.fix ht]
  rfl

theorem near_orbit : ∀ᶠ w in 𝓝 (0:Plane), LensLattice.reduce w +ᵥ p ∈ a.chart.target := by
  have h : Continuous (fun w => LensLattice.reduce w +ᵥ p) := reduce_cont.vadd continuous_const
  exact h.continuousAt.eventually (a.chart.open_target.eventually_mem
    (by dsimp; rw [map_zero,zero_vadd]; exact a.here))

theorem R_fix (ht : t +ᵥ p = p) (v : Plane) :
    R a.chart t (velocity a.chart v) = velocity a.chart v := by
  have e : move a.chart t ∘ orbit a.chart =ᶠ[𝓝 0] orbit a.chart := by
    filter_upwards [a.near_orbit] with w hw
    rw [Function.comp_apply,orbit,joint,move,move,a.center,a.chart.right_inv hw,
      ← add_vadd,add_comm,add_vadd,ht]
  have z : orbit a.chart 0 = 0 := a.move_zero _ a.at_zero
  have h : DifferentiableAt ℝ (move a.chart t) (orbit a.chart 0) := by
    rw [z]
    exact (a.near ht).differentiableAt one_ne_zero
  have g := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ h a.dorbit.differentiableAt,z] at g
  exact DFunLike.congr_fun g v

#print axioms dorbit
#print axioms R_add
#print axioms R_fix
end Normal
end PC3461.Action
end
