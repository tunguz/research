import IntrinsicCoordinates

/- From the unreduced local tensor equation to the global proper-distance boundary problem and the same Gaussian null potential on every free orbit. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace PC3461.Intrinsic
open PC3461.Field PC3461.Action LensTorus Polar Section Walk
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
variable {a : Data H} {d : Line.Model H} {k : Track a d}
    {p q : H} {b s t z : ℝ} {w r : Torus} {n v : T} {x : Domain}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable [ContinuousVAdd Torus H] [T2Space H]

theorem reduce (B : MetricAtlas.Rechart A a) (v : Vacuum A Λ F) (k : Track a d) :
    Distance.Equation Λ k.raw ∧
      ∀ t ∈ Ioo 0 k.L, ∀ r : Torus, F (r +ᵥ k.path t) = Distance.coefficient Λ k.raw t := by
  constructor
  · intro t ht
    obtain ⟨f,u⟩ := coordinates B k 0 ht
    exact u.components.horizon (v _ _ _ u.inside u.smooth u.rank).1
  intro t ht r
  obtain ⟨f,u⟩ := coordinates B k r ht
  have j := (v _ _ _ u.inside u.smooth u.rank).2
  rw [u.point.self_of_nhds,orbitPoint,show LensLattice.reduce ((0,t) : Domain).1=0 from
    map_zero _,add_zero] at j
  exact j.trans u.components.coefficient

open Orbit
variable {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

theorem produce (B : MetricAtlas.Rechart A a) (v : Vacuum A Λ F) (cov : IsCoveringMap π)
    (surj : Function.Surjective π) :
    ∃ (d : Line.Model H) (k : Track a d) (P Q : Rod) (i : Input k.raw),
      i.left.u=rod P ∧ i.right.u=rod Q ∧
      Line.AxisAt (k.path 0) P ∧ Line.AxisAt (k.path k.L) Q ∧ det P Q ≠ 0 ∧
      Distance.Equation Λ k.raw ∧
      ∀ t ∈ Ioo 0 k.L, ∀ r : Torus, F (r +ᵥ k.path t) = Distance.coefficient Λ k.raw t := by
  have : ConnectedSpace H := surj.connectedSpace cov.continuous
  obtain ⟨d⟩ := Line.model cov surj a.action
  obtain ⟨k⟩ := Walk.build a d
  obtain ⟨P,Q,i,l,r,e,u,m⟩ := k.boundary cov surj
  exact ⟨d,k,P,Q,i,l,r,e,u,m,reduce B v k⟩

#print axioms reduce
#print axioms produce
end PC3461.Intrinsic
end
