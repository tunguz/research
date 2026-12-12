import ActionSingular
import PolarResult

/- Smooth invariant Riemannian metric and one-form in orthonormal normal charts. Torus periods are one turn. Metric coefficients use angular generators per radian. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action Polar
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

def transition (c d : Action.Chart H) (t : Torus) (u : T) := d.symm (t +ᵥ c u)
def V (c : Action.Chart H) (u : T) := fderiv ℝ (fun w : Plane => joint c (w,u)) 0
def radians (i : Fin 2) : Plane := if i=0 then ((2*Real.pi)⁻¹,0) else (0,(2*Real.pi)⁻¹)
def generator (c : Action.Chart H) (u : T) (i : Fin 2) := V c u (radians i)
def rod (P : Orbit.Rod) : Vec := ![P.1,P.2]

structure Data (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  action : Action.Geometry H
  g : H → T → T →L[ℝ] T →L[ℝ] ℝ
  h : H → T → T →L[ℝ] ℝ
  smooth_g : ∀ p u, u ∈ (action.chart p).chart.source → ContDiffAt ℝ ∞ (g p) u
  smooth_h : ∀ p u, u ∈ (action.chart p).chart.source → ContDiffAt ℝ ∞ (h p) u
  sym : ∀ p u, u ∈ (action.chart p).chart.source → ∀ v w, g p u v w = g p u w v
  positive : ∀ p u, u ∈ (action.chart p).chart.source → ∀ v : T, v ≠ 0 → 0 < g p u v v
  gauss : ∀ p u, u ∈ (action.chart p).chart.source → ∀ v, g p u u v = dot u v
  center : ∀ p v w, g p 0 v w = dot v w
  smooth : ∀ p q (x : Plane × T), x.2 ∈ (action.chart p).chart.source →
    LensLattice.reduce x.1 +ᵥ (action.chart p).chart x.2 ∈ (action.chart q).chart.target →
    ContDiffAt ℝ ∞ (fun z : Plane × T =>
      transition (action.chart p).chart (action.chart q).chart (LensLattice.reduce z.1) z.2) x
  invariant : ∀ p q (t : Torus) u, u ∈ (action.chart p).chart.source →
    t +ᵥ (action.chart p).chart u ∈ (action.chart q).chart.target →
    let f := transition (action.chart p).chart (action.chart q).chart t
    (∀ v w, g q (f u) (fderiv ℝ f u v) (fderiv ℝ f u w) = g p u v w) ∧
    ∀ v, h q (f u) (fderiv ℝ f u v) = h p u v

namespace Data
variable (a : Data H)
abbrev coord (p : H) := (a.action.chart p).chart
def G (p : H) (u : T) (i j : Fin 2) :=
  a.g p u (generator (a.coord p) u i) (generator (a.coord p) u j)
def B (p : H) (u : T) (i : Fin 2) := a.h p u (generator (a.coord p) u i)
end Data

theorem V_zero (c : Action.Chart H) : V c 0 = velocity c := rfl

#print axioms V_zero
end PC3461.Field
end
