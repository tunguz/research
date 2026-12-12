import RadialPolar

/- Centered charts with a smooth metric satisfying the Gauss identity.
There is no assumption on their shape or stabilizer covariance, and
the metric at the center is derived. All changes of chart and angular
translations preserve the metric and one-form. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Field
open LensTorus PC3461.Action

structure Atlas (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  coord : H → Action.Chart H
  at_zero : ∀ p, 0 ∈ (coord p).source
  point : ∀ p, coord p 0=p
  effective : ∀ t : Torus, (∀ p : H, t +ᵥ p=p) → t=0
  g : H → T → T →L[ℝ] T →L[ℝ] ℝ
  h : H → T → T →L[ℝ] ℝ
  smooth_g : ∀ p u, u ∈ (coord p).source → ContDiffAt ℝ ∞ (g p) u
  smooth_h : ∀ p u, u ∈ (coord p).source → ContDiffAt ℝ ∞ (h p) u
  sym : ∀ p u, u ∈ (coord p).source → ∀ v w, g p u v w = g p u w v
  positive : ∀ p u, u ∈ (coord p).source → ∀ v : T, v ≠ 0 → 0 < g p u v v
  gauss : ∀ p u, u ∈ (coord p).source → ∀ v, g p u u v = dot u v
  smooth : ∀ p q (x : Plane × T), x.2 ∈ (coord p).source →
    LensLattice.reduce x.1 +ᵥ coord p x.2 ∈ (coord q).target →
    ContDiffAt ℝ ∞ (fun z : Plane × T =>
      transition (coord p) (coord q) (LensLattice.reduce z.1) z.2) x
  invariant : ∀ p q (t : Torus) u, u ∈ (coord p).source →
    t +ᵥ coord p u ∈ (coord q).target →
    let f := transition (coord p) (coord q) t
    (∀ v w, g q (f u) (fderiv ℝ f u v) (fderiv ℝ f u w) = g p u v w) ∧
    ∀ v, h q (f u) (fderiv ℝ f u v) = h p u v

def innerL (u : T) : T →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dot u
      map_add' := dot_add u
      map_smul' := fun m x => dot_smul u x m }

namespace Atlas
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  (a : Atlas H) {p : H} {s : Torus} {x : T}

theorem center (p : H) (v w : T) : a.g p 0 v w = dot v w := by
  have d : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const v
  have g := ((a.smooth_g p _ (a.at_zero p)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 d (by simp)
  have b := (g.clm_apply d).clm_apply (hasDerivAt_const (0:ℝ) w)
  have j := (innerL w).hasFDerivAt.comp_hasDerivAt 0 d
  have u : (fun t : ℝ => a.g p (t • v) (t • v) w) =ᶠ[𝓝 0] (fun t => innerL w (t • v)) := by
    filter_upwards [d.continuousAt.eventually ((a.coord p).open_source.eventually_mem
      (by simpa using a.at_zero p))] with t ht
    rw [a.gauss _ _ ht,dot_comm]
    rfl
  have e := b.unique (j.congr_of_eventuallyEq u)
  change _ = dot w v at e
  simpa [dot_comm w v] using e

theorem here (p : H) : p ∈ (a.coord p).target := by
  simpa [a.point] using (a.coord p).map_source (a.at_zero p)
theorem zero (p : H) : (a.coord p).symm p=0 := by
  simpa [a.point] using (a.coord p).left_inv (a.at_zero p)

theorem smooth_move (s : Torus) (hx : x ∈ (a.coord p).source)
    (ht : s +ᵥ a.coord p x ∈ (a.coord p).target) :
    ContDiffAt ℝ ∞ (Action.move (a.coord p) s) x := by
  obtain ⟨w,rfl⟩ := LensLattice.surjective s
  exact (a.smooth p p (w,x) hx ht).comp (f:=fun y => (w,y)) x (by fun_prop)

theorem fix (hs : s +ᵥ p=p) : Action.move (a.coord p) s 0=0 := by
  rw [Action.move,a.point,hs,a.zero]

theorem orthogonal (hs : s +ᵥ p=p) (u v : T) :
    dot (R (a.coord p) s u) (R (a.coord p) s v)=dot u v := by
  have h : s +ᵥ a.coord p 0 ∈ (a.coord p).target := by rw [a.point,hs]; exact a.here p
  have e := (a.invariant p p s _ (a.at_zero p) h).1 u v
  change a.g p (Action.move (a.coord p) s 0) (R (a.coord p) s u) (R (a.coord p) s v)=_ at e
  rwa [a.fix hs,a.center,a.center] at e

#print axioms center
#print axioms smooth_move
#print axioms orthogonal
end Atlas
end PC3461.Field
end
