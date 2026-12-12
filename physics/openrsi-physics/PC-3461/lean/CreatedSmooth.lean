import CreatedFields
import CreatedPotential

/- The centered tensors are smooth as operator-valued functions.
The potential is smooth in all the same coordinates. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Created
open Global LensTorus PC3461.Action Geodesic
attribute [local instance] iD iD' iM iM'

theorem smooth_eval {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Pair.T → T →L[ℝ] Y} {x : Pair.T}
    (h : ∀ u, ContDiffAt ℝ ∞ (fun y => f y u) x) : ContDiffAt ℝ ∞ f x := by
  let b := Module.finBasis ℝ T
  have e : f = fun y => ∑ i, (ContinuousLinearMap.smulRightL ℝ T Y
        (b.coord i).toContinuousLinearMap) (f y (b i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro z
    have m := congrArg (f y) (b.sum_repr z)
    simp only [map_sum,map_smul] at m
    rw [sum_apply]
    exact m.symm
  rw [e]
  exact ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ T Y (b.coord i).toContinuousLinearMap).contDiff.contDiffAt.comp
      x (h (b i))

variable {s : ℝ} {M : Space} (D : Atlas.Filling M s)
    (fa : Full M) (ha : Twisted M) (hs : s^2=1) {x : Pair.T}

include fa ha hs in
theorem smooth_g (Λ : ℝ) (hx : x ∈ Pair.solid) : ContDiffAt ℝ ∞ (G Λ D.field) x := by
  have m (u : T) : ContDiffAt ℝ ∞ (fun y => Pair.metric D.field y (lin u)) x :=
    (Pair.smooth D ha hs hx (lin u)).1.comp (f:=fun z => (z,lin u)) x
      (contDiffAt_id.prodMk contDiffAt_const)
  apply smooth_eval
  intro u
  apply smooth_eval
  intro w
  apply ((contDiffAt_const (c:=(-Λ)⁻¹)).mul
    ((((m (u+w)).sub (m u)).sub (m w)).div_const 2)).congr_of_eventuallyEq
  filter_upwards [Pair.solid_open.eventually_mem hx] with y hy using polar D fa ha hs Λ hy u w

include fa ha hs in
theorem smooth_h (hx : x ∈ Pair.solid) : ContDiffAt ℝ ∞ (B D.field) x := by
  apply smooth_eval
  intro u
  apply ((Pair.smooth D ha hs hx (lin u)).2.comp (f:=fun z => (z,lin u)) x
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
  filter_upwards [Pair.solid_open.eventually_mem hx] with y hy using covector D fa ha hs hy u

include ha hs in
theorem smooth_F (hx : x ∈ Pair.solid) : ContDiffAt ℝ ∞ (Gaussian.F D.field) x := by
  have k : ContDiffAt ℝ ∞ (Gaussian.potential D.field) x :=
    (D.smooth ha hs (x:=(0,1,x)) hx AdSGeometry.T).comp
      (f:=fun y => (((0:ℝ),(1:ℝ),y),AdSGeometry.T)) x (by fun_prop)
  exact k.div ((Pair.warp_smooth D ha hs hx).pow 2) (pow_ne_zero _ (Pair.warp_pos D hs hx).ne')

#print axioms smooth_g
#print axioms smooth_h
#print axioms smooth_F
end PC3461.Created
end
