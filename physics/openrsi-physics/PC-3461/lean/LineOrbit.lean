import LineEnds
import OrbitModel
import SphereCover

/- From local orbit charts and a compact simply connected cover to the primitive interval, deck subgroup, torus periods, equivariant homeomorphism and fundamental group. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]

abbrev Space (H : Type*) [AddAction Torus H] := Quotient (AddAction.orbitRel Torus H)
def project : H → Space H := Quotient.mk (AddAction.orbitRel Torus H)

theorem quotient : Action.Quotient (project (H:=H)) := by
  refine ⟨isQuotientMap_quotient_mk',fun y z => ?_⟩
  unfold project
  rw [eq_comm,Quotient.eq,AddAction.orbitRel_apply,AddAction.mem_orbit_iff]

omit [AddAction Torus H] in
theorem fundamental {n : ℕ} [NeZero n] {u : (ZMod n)ˣ} (F : H ≃ₜ Global.Horizon u)
    (y : H) : Nonempty (FundamentalGroup H y ≃* Multiplicative (ZMod n)) := by
  have := Spherical.simple
  have cov : IsAddQuotientCoveringMap (Global.orbit u) (deck u) :=
    isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
  have c := cov.homeomorph_comp F.symm
  obtain ⟨z,hz⟩ := Global.orbit_surj u (F y)
  have e := c.fundamentalGroupEquiv (x:=y)
    ⟨z,by change F.symm (Global.orbit u z) = y; rw [hz,F.symm_apply_apply]⟩
  exact ⟨(e.trans (Spherical.reverse _)).trans
    (AddEquiv.toMultiplicative (AddEquiv.ofBijective (Spherical.encode u) (Spherical.bijective u)).symm)⟩

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}
    (cov : IsCoveringMap π) (surj : Function.Surjective π)

include cov surj

theorem diagram {q : H → X} (h : Action.Quotient q) (s : ∀ p, Action.GeneralLocal q p) :
    ∃ (P Q : Rod) (d : LocalData P Q H) (σ : X ≃ₜ Segment), d.σ = σ ∘ q := by
  have : CompactSpace H := surj.compactSpace cov.continuous
  have : ConnectedSpace H := surj.connectedSpace cov.continuous
  have : T2Space X := hausdorff h
  have : CompactSpace X := h.topology.surjective.compactSpace h.topology.continuous
  have : ConnectedSpace X := h.topology.surjective.connectedSpace h.topology.continuous
  exact primitive h s (descends (h.topology.continuous.comp cov.continuous)
    ((orbit_open h).comp cov.isOpenMap) (h.topology.surjective.comp surj))
    (descends cov.continuous cov.isOpenMap surj)

theorem universal (s : ∀ p : H, Action.GeneralLocal project p) :
    ∃ (P Q : Rod) (d : Slice P Q H) (σ : Space H ≃ₜ Segment)
      (n : ℕ) (_ : NeZero n) (u : (ZMod n)ˣ) (F : H ≃ₜ Global.Horizon u),
        (det P Q).natAbs = n ∧ (turns P Q).ker = deck u ∧ periods P Q = LensLattice.lattice u ∧
        Glued d u F ∧ (∀ y, Global.radialCoord u (F y) = (σ (project y)).val) ∧
        ∀ y, Nonempty (FundamentalGroup H y ≃* Multiplicative (ZMod n)) := by
  obtain ⟨P,Q,h,σ,e⟩ := diagram cov surj quotient s
  obtain ⟨a,r⟩ := h.diagram
  let d := a.slice cov surj
  obtain ⟨n,nz,w,u,⟨t,p,F,g⟩,_⟩ := Orbit.classify d
  refine ⟨P,Q,d,σ,n,nz,u,F,w,t,p,g,fun y => ?_,fundamental F⟩
  rw [radial h r g,e]
  rfl

#print axioms quotient
#print axioms fundamental
#print axioms diagram
#print axioms universal
end PC3461.Line
end
