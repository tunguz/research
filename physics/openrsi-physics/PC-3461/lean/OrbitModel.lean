import OrbitPrincipal
import OrbitPhysical

/- A torus action with the indicated local orbit structure and a
compact simply connected cover determines a lens quotient and its
periods. The metric is specified in the volume coordinate and in
the chosen ordered, signed primitive rod basis. The topological
slice theorem itself is not an input from the ODE. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H] [T2Space H]
  [ContinuousVAdd Torus H] {P Q : Rod} (h : LocalData P Q H)
  {W : Type*} [TopologicalSpace W] [CompactSpace W]
  [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {π : W → H}

omit [T2Space H] [ContinuousVAdd Torus H] in
theorem radial {n : ℕ} [NeZero n] {q : (ZMod n)ˣ} {s : Slice P Q H} {F : H ≃ₜ Horizon q}
    (es : Function.RightInverse s.path h.σ) (g : Glued s q F) (y : H) :
    radialCoord q (F y) = (h.σ y).val := by
  obtain ⟨⟨x,t⟩,rfl⟩ := s.surj y
  have e : h.σ (s.sweep (x,t)) = x :=
    ((h.fibers (s.path x) _).mpr ⟨turns P Q t,rfl⟩).symm.trans (es x)
  rw [e]
  change radialCoord q (F (turns P Q t +ᵥ s.path x)) = _
  rw [g.2 t _ _ (g.1 x)]
  exact volume x t

omit [T2Space H] in
theorem quotient {n : ℕ} [NeZero n] {q : (ZMod n)ˣ} {s : Slice P Q H} {F : H ≃ₜ Horizon q}
    (es : Function.RightInverse s.path h.σ) (g : Glued s q F) :
    Topology.IsQuotientMap h.σ := by
  have compact : CompactSpace H := by
    have c := isCompact_range s.continuous
    rw [s.surj.range_eq] at c
    exact ⟨c⟩
  apply Topology.IsQuotientMap.of_surjective_continuous es.surjective
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have cr : Continuous (radialCoord q) := continuous_quot_lift _ coord_cont
  exact (cr.comp F.continuous).congr (radial h es g)

/-- From local cohomogeneity-one data and a compact simply connected
cover obtain the quotient topology, angular periods and agreement of
the physical and normalized projections on the whole interval. -/
theorem geometric {Λ a b : ℝ} {d : OrbitData} (cov : IsCoveringMap π)
    (surj : Function.Surjective π) (hl : Λ < 0) (reg : RegularSphericalData a b d)
    (vac : VacuumEquations Λ a b d) :
    ∃ (s : Slice P Q H) (p : Norm.Frame Λ a b d) (n : ℕ) (_ : NeZero n)
      (q : (ZMod n)ˣ) (F : H ≃ₜ Horizon q),
      (det P Q).natAbs = n ∧ periods P Q = LensLattice.lattice q ∧ Glued s q F ∧
      Topology.IsQuotientMap h.σ ∧ (∀ y, radialCoord q (F y) = (h.σ y).val) ∧
      Full p.space ∧ Twisted p.space ∧
      (∀ x, ξ x ∈ Ioo a b → ∀ y z, p.space.chart.g (p.change x)
        (D p.change x y) (D p.change x z) = -Λ*Norm.metric d p.c x y z) ∧
      ∀ V R (x : Segment) z,
        spacetime p F (V,R,turns P Q (LensLattice.reduce z) +ᵥ s.path x) =
          p.project q (original p V R (Norm.Frame.φ a b x.val) z) := by
  obtain ⟨k,ek⟩ := h.diagram
  let s := k.slice cov surj
  obtain ⟨p,n,nz,q,F,en,lat,g,full,tw,met,proj⟩ := physical s hl reg vac
  exact ⟨s,p,n,nz,q,F,en,lat,g,quotient h ek g,radial h ek g,full,tw,met,proj⟩

#print axioms radial
#print axioms quotient
#print axioms geometric
end PC3461.Orbit
end
