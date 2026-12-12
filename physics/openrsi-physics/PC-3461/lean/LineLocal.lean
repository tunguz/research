import LineHausdorff

/- Identify the orbit coordinate and local sections from a presentation of the quotient. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Line
variable {X : Type*} [TopologicalSpace X]
open LensTorus Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {q : H → X} (h : Action.Quotient q)
    (s : ∀ p, Action.GeneralLocal q p)

variable [T2Space X] [ConnectedSpace X] [CompactSpace X]
include h s

theorem present (l : Lifts X) :
    ∃ σ : X ≃ₜ Segment, ∀ p : H,
      ((σ (q p)).val ∈ Global.J → FreeAt p) ∧
      ((σ (q p)).val = -1 ∨ (σ (q p)).val = 1 → EdgeAt p) := by
  have k : Boxes X := by
    intro x
    obtain ⟨p,rfl⟩ := h.topology.surjective x
    obtain ⟨u,a,b,c,_⟩ := shrink h (s p)
    exact ⟨q ∘ u,a,b,c.patch,c.mem⟩
  have e (x : X) : Center x ∨ EndPoint x := by
    obtain ⟨p,rfl⟩ := h.topology.surjective x
    exact (classify h l (s p)).imp And.left And.left
  obtain ⟨σ,z⟩ := interval k l e
  refine ⟨σ,fun p => ?_⟩
  rcases classify h l (s p) with ⟨c,f⟩|⟨a,w⟩
  · exact ⟨fun _ => f,fun he => (incompatible c ((z _).mpr he)).elim⟩
  refine ⟨fun i => ?_,fun _ => w⟩
  rcases (z _).mp a with hl|hr
  · exact (i.1.ne hl.symm).elim
  exact (i.2.ne hr).elim

omit [ConnectedSpace X] [CompactSpace X] in
theorem transversal_data (σ : X ≃ₜ Segment) :
    ∃ d : Interval H, d.σ = σ ∘ q := by
  refine ⟨⟨σ ∘ q,?_,?_⟩,rfl⟩
  · intro y z
    rw [Function.comp_apply,Function.comp_apply,σ.injective.eq_iff,h.fibers]
  intro x
  obtain ⟨u,a⟩ := h.topology.surjective (σ.symm x)
  obtain ⟨v,b,c,o,_⟩ := shrink h (s u)
  rw [a] at o
  obtain ⟨U,hU,f,cf,ef⟩ := box_lift o
  refine ⟨σ.symm ⁻¹' U,(σ.symm.continuous.tendsto x) hU,f ∘ σ.symm,
    cf.comp σ.symm.continuous.continuousOn (mapsTo_preimage _ _),fun y hy => ?_⟩
  simp only [Function.comp_apply,ef _ hy,σ.apply_symm_apply]

#print axioms present
#print axioms transversal_data
end PC3461.Line
end
