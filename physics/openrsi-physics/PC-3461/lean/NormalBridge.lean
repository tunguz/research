import NormalPullback

/- From arbitrary smooth centered metric charts to orthonormal
normal charts for the effective torus action. Both tensors are
pulled back along the constructed smooth coordinate maps. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace PC3461.Field.MetricAtlas
open LensTorus PC3461.Action PC3461.Geodesic
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

namespace Coordinates
variable {a : MetricAtlas H} (c : Coordinates a)

theorem invariant (p q : H) (t : Torus) (x : T) (hx : x ∈ (c.chart p).source)
    (ht : t +ᵥ c.chart p x ∈ (c.chart q).target) :
    let f := transition (c.chart p) (c.chart q) t
    (∀ v w, c.G q (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = c.G p x v w) ∧
    ∀ v, c.B q (f x) (fderiv ℝ f x v) = c.B p x v := by
  let F := transition (c.chart p) (c.chart q) t
  let f := transition (a.coord p) (a.coord q) t
  have e : c.φ q (F x)=f (c.φ p x) := (c.φ q).right_inv ht.2
  have h := a.invariant p q t (c.φ p x) hx.2 ht.1
  constructor
  · intro v w
    change c.G q (F x) (Jac F x v) (Jac F x w)=_
    rw [G_eval,c.shift_D _ _ _ _ hx ht,c.shift_D _ _ _ _ hx ht,e]
    exact h.1 _ _
  intro v
  change c.B q (F x) (Jac F x v)=_
  rw [B_eval,c.shift_D _ _ _ _ hx ht,e]
  exact h.2 _

def atlas : Atlas H where
  coord := c.chart
  at_zero := c.at_zero
  point := c.point
  effective := a.effective
  g := c.G
  h := c.B
  smooth_g := c.smooth_G
  smooth_h := c.smooth_B
  sym := fun p _ hx _ _ => a.sym p _ hx.2 _ _
  positive := fun p _ hx _ hu => a.positive p _ hx.2 _
    (fun e => hu ((c.valid p).injective hx.1 (e.trans (map_zero _).symm)))
  gauss := fun p _ hx v => (c.valid p).gauss _ hx.1 v
  smooth := c.smooth_shift
  invariant := c.invariant

theorem preserves {d : Data H} (h : c.atlas.Agreement d) : a.Preserves d := by
  refine ⟨c.φ,fun p => (c.valid p).center,fun p _ hx => (h.source p hx).1,
    fun p _ hx => (h.source p hx).2,
    fun p x hx => ((c.valid p).smooth _ hx).contDiffWithinAt,
    fun p y hy => ((c.valid p).reverse _ hy).contDiffWithinAt,
    fun p x _ => h.chart p x,?_,?_⟩
  · intro p x _ v w
    rw [h.metric]
    rfl
  intro p x _ v
  rw [h.form]
  rfl
end Coordinates

theorem normalize [ContinuousVAdd Torus H] [T2Space H] (a : MetricAtlas H) :
    ∃ d : Data H, a.Preserves d := by
  choose φ h using fun p => (a.localMetric p).change
  let c : Coordinates a := ⟨φ,h⟩
  obtain ⟨d,k⟩ := c.atlas.data
  exact ⟨d,c.preserves k⟩

#print axioms Coordinates.invariant
#print axioms Coordinates.atlas
#print axioms Coordinates.preserves
#print axioms normalize
end PC3461.Field.MetricAtlas
end
