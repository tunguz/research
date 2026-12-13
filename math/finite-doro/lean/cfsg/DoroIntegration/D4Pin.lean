import DoroIntegration.D4PinBlock
import DoroIntegration.D4PinQuotient
import CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.Kernel
import CFSG.LieType.Chevalley.AdjointCenter
import CFSG.LieType.Chevalley.TwistUnipotent

/-!
# A pinned comparison of the projective split D₄ models

AxiomMath's minuscule model has both an eight-dimensional block action
and an adjoint action. The kernel inclusion for these representations
allows descent to the quotient by scalar signs, preserving the eight
signed simple root maps computed in `D4PinBlock`.
-/

noncomputable section
namespace Doro.Imported

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg.Minuscule CFSG.TauCetiBridge.Twisted
  CFSG.TauCetiBridge.Minuscule CFSG.HardMathSupport.Lang.Coordinator.D4Bridge

namespace PinBlock

variable (F : Type) [Field F]

theorem vec_mem (g : d4tData_valid.minGroup F) : vec F g ∈ elementary F := by
  have h : (⊤ : Subgroup (d4tData_valid.minGroup F)) ≤ (elementary F).comap (vec F) := by
    rw [← CFSG.LieType.Steinberg.Isogeny.closure_xm_simple_eq_top d4tData_valid F]
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i,t,h⟩
    obtain ⟨m,rfl⟩ := pinIndex.surjective i
    obtain ⟨n,rfl⟩ : ∃ n, n.rotate = m := ⟨m.rotate.rotate,by cases m <;> rfl⟩
    rcases h with rfl|rfl
    · erw [← code_pos n]
      change vec F (generator F n false t) ∈ elementary F
      rw [vec_generator]
      exact (pinRoot n false t).property
    · erw [← code_neg n]
      change vec F (generator F n true t) ∈ elementary F
      rw [vec_generator]
      exact (pinRoot n true t).property
  exact h (Subgroup.mem_top g)

def block : d4tData_valid.minGroup F →* elementary F :=
  (vec F).codRestrict _ (vec_mem F)

theorem block_generator (n : Node) (o : Bool) (t : F) :
    block F (generator F n o t) = pinRoot n o t :=
  Subtype.ext (vec_generator F n o t)

theorem block_surjective : Function.Surjective (block F) := by
  rw [← MonoidHom.range_eq_top, ← top_le_iff, ← closure_pinRoots F]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨n,o,t,rfl⟩
  exact ⟨_,block_generator F n o t⟩

def adj : d4tData_valid.minGroup F →* adjointGroup .D4 F :=
  (adMin d4tData_valid posDef_cartan_D4 d4tSigns_check F).codRestrict _ fun g => by
    rw [← range_adMin d4tData_valid posDef_cartan_D4 d4tSigns_check F]
    exact ⟨g,rfl⟩

theorem adj_surjective : Function.Surjective (adj F) := by
  rintro ⟨x,hx⟩
  rw [← range_adMin d4tData_valid posDef_cartan_D4 d4tSigns_check F] at hx
  obtain ⟨g,rfl⟩ := hx
  exact ⟨g,rfl⟩

theorem adj_pos (n : Node) (t : F) :
    adj F (generator F n false t) = xElement (τ := .D4) (pinIndex n.rotate) t := by
  rw [generator, code_pos]
  exact Subtype.ext (adMin_xm_single d4tData_valid posDef_cartan_D4 d4tSigns_check F _ _)

theorem adj_neg (n : Node) (t : F) :
    adj F (generator F n true t) = yElement (τ := .D4) (pinIndex n.rotate) t := by
  rw [generator, code_neg]
  exact Subtype.ext (adMin_xm_neg_single d4tData_valid posDef_cartan_D4 d4tSigns_check F _ _)

theorem ker_le : (block F).ker ≤ (adj F).ker := by
  intro g hg
  have hv : vec F g = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  have hb : blockRep F g = 1 := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨v,rfl⟩ := (coords F).surjective y
    change blockRep F g (coords F v) = coords F v
    apply (Equiv.symm_apply_eq (coords F)).1
    exact DFunLike.congr_fun hv v
  exact Subtype.ext (adMin_eq_one_of_blockRep_eq_one hb)

end PinBlock

open PinBlock

/-- Simultaneous equality on every parameter, with the same numbering
and signs on positive and negative simple roots. -/
theorem pinned_equiv (F : Type) [Field F] [Finite F] [IsSimpleGroup (Projective F)] :
    ∃ e : Projective F ≃* adjointGroup .D4 F,
      (∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t) ∧
      ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (pinIndex n) t := by
  obtain ⟨e,he⟩ := descend_pinned (block F) (adj F) (block_surjective F) (adj_surjective F)
    (ker_le F) center_adjointGroup_eq_bot
    ⟨_, xElement_ne_one (τ := .D4) (j := pinIndex .central) (one_ne_zero : (1 : F) ≠ 0)⟩
  have hp (n : Node) (o : Bool) (t : F) :
      e (projectivePin n o t) = adj F (generator F n o t) := by
    rw [← he,block_generator]
    rfl
  refine ⟨(graphRotation F).symm.trans e, ?_, ?_⟩
  · intro m t
    obtain ⟨n,rfl⟩ : ∃ n, n.rotate = m := ⟨m.rotate.rotate,by cases m <;> rfl⟩
    rw [MulEquiv.trans_apply, ← graphRotation_pin, MulEquiv.symm_apply_apply, hp, adj_pos]
  · intro m t
    obtain ⟨n,rfl⟩ : ∃ n, n.rotate = m := ⟨m.rotate.rotate,by cases m <;> rfl⟩
    rw [MulEquiv.trans_apply, ← graphRotation_pin, MulEquiv.symm_apply_apply, hp, adj_neg]

end Doro.Imported
