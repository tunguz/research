import DoroPilot.D4ProjectivePin
import DoroPilot.D4Center

/-!
# Descent of a common representation to the projective quotient

The vector and adjoint actions share the minuscule covering group.
The adjoint action factors through the vector action. The lemma here
retains their agreement on each chosen generator after quotienting.
-/

namespace Doro.Imported
open Doro.D4

theorem descend_pinned {F : Type} [Field F] [IsSimpleGroup (Projective F)]
    {G H : Type} [Group G] [Group H]
    (b : G →* elementary F) (a : G →* H)
    (hb : Function.Surjective b) (ha : Function.Surjective a)
    (hk : b.ker ≤ a.ker) (hc : Subgroup.center H = ⊥) (hnt : ∃ h : H, h ≠ 1) :
    ∃ e : Projective F ≃* H, ∀ g, e (QuotientGroup.mk' (scalarSubgroup F) (b g)) = a g := by
  let q := QuotientGroup.quotientKerEquivOfSurjective b hb
  let φ := (QuotientGroup.lift b.ker a hk).comp q.symm.toMonoidHom
  have hp (g : G) : φ (b g) = a g := by
    have h : q.symm (b g) = (g : G ⧸ b.ker) := (MulEquiv.symm_apply_eq _).2 rfl
    unfold φ
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h,
      QuotientGroup.lift_mk]
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨g,rfl⟩ := ha y
    exact ⟨b g,hp g⟩
  have hz : scalarSubgroup F ≤ φ.ker := by
    rw [← center_eq_scalarSubgroup]
    intro z h
    have h' : φ z ∈ Subgroup.center H :=
      Subgroup.map_center_le_center hs ⟨z,h,rfl⟩
    rwa [hc,Subgroup.mem_bot] at h'
  let f := QuotientGroup.lift (scalarSubgroup F) φ hz
  have hf (g : G) : f (QuotientGroup.mk' _ (b g)) = a g := hp g
  have hon : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := ha y
    exact ⟨_,hf g⟩
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right
    intro h
    obtain ⟨y,hy⟩ := hnt
    obtain ⟨x,rfl⟩ := hon y
    exact hy (MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top x))
  exact ⟨MulEquiv.ofBijective f ⟨hinj,hon⟩,hf⟩

end Doro.Imported
