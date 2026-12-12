import BridgeBasis

/- The global equivariant homeomorphism carries the entire orthogonal section to the normalized lens model. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Bridge
open PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

structure Built (k : Track a d) (Λ : ℝ) where
  g : Gauge k Λ
  p : Norm.Frame Λ 0 k.raw.b (change g.M g.i.data)
  P : Rod
  Q : Rod
  signed₁ : P=g.P ∨ P= -g.P
  signed₂ : Q=g.Q ∨ Q= -g.Q
  axis₁ : basis g.M g.orientation (vector P) = p.rod 1
  axis₂ : basis g.M g.orientation (vector Q) = p.rod (-1)
  s : Slice P Q H
  path : ∀ x : Segment, s.path x = k.path (time k x)
  n : ℕ
  [nz : NeZero n]
  u : (ZMod n)ˣ
  φ : H ≃ₜ Horizon u
  order : (det P Q).natAbs = n
  physical : (det g.P g.Q).natAbs = n
  deck_group : (turns P Q).ker = deck u
  periods : Orbit.periods P Q = LensLattice.lattice u
  glued : Glued s u φ

attribute [instance] Built.nz

theorem construct [T2Space H] [ContinuousVAdd Torus H] (g : Gauge k Λ) (hl : Λ < 0) : Nonempty (Built k Λ) := by
  obtain ⟨p⟩ := Norm.exists_frame hl g.regular g.vacuum
  let h := timed g.i.geometry p g.l g.r
  obtain ⟨P,Q,s,e,o,v,w,hP,hQ⟩ := signed_data h p g.axis_l g.axis_r
  obtain ⟨n,nz,ord,u,⟨ker,lat,f,gl⟩,_⟩ := Orbit.classify s
  exact ⟨⟨g,p,P,Q,hP,hQ,v,w,s,fun x => congrFun e x,n,u,f,ord,o.trans ord,ker,lat,gl⟩⟩

namespace Built
variable (o : Built k Λ)

theorem at_time {t : ℝ} (ht : t ∈ Icc 0 k.L) :
    index k t ∈ Global.I ∧ o.φ (k.path t) = orbit o.u (initial (index k t)) := by
  obtain ⟨x,hx,e⟩ := clock o.g.i.geometry o.p ht
  have h := o.glued.1 x
  rw [o.path,hx,e] at h
  exact ⟨e ▸ x.property,h⟩

theorem carried {t : ℝ} (ht : t ∈ Icc 0 k.L) (w : Torus) :
    o.φ (turns o.P o.Q w +ᵥ k.path t) = orbit o.u (rotateS w (initial (index k t))) :=
  o.glued.2 w _ _ (o.at_time ht).2

theorem lattice : angularLattice (basis o.g.M o.g.orientation) = o.p.periods o.u :=
  lattice_eq o.p o.axis₁ o.axis₂ o.s.independent o.periods

theorem topology (x : H) :
    Nonempty (FundamentalGroup H x ≃* Multiplicative (ZMod o.n)) :=
  Line.fundamental o.φ x
end Built

#print axioms construct
#print axioms Built.at_time
#print axioms Built.carried
#print axioms Built.lattice
#print axioms Built.topology
end PC3461.Bridge
end
