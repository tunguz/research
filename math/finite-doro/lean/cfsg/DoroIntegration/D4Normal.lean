-- Adapted from AxiomMath/CFSG, HardMathSupport/Lang/D4Three/NormalForm.lean,
-- Apache-2.0. The pinned graph section realizes all six arm permutations.
import DoroIntegration.D4Shape

/-! # A normal form for arbitrary automorphisms of split D₄

After simultaneous adjustment of opposite Sylow subgroups, an automorphism
permutes the simple root pairs. Composing with the inverse pinned graph map
then leaves each pair invariant, so the common field parameter theorem
applies without imposing an order condition on the automorphism.
-/

namespace Doro.Imported.Split

open Doro.D4 CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Lang.D4Three

local notation "S₃" => Equiv.Perm (Fin 3)
local notation "G" => adjointGroup Tag.D4

variable {F : Type} [Field F]

theorem Pins.normal [Finite F] {e : Projective F ≃* G F} (h : Pins e) (α : MulAut (G F)) :
    ∃ (g : G F) (β : MulAut (G F)) (p : S₃) (σ : RingAut F),
      α = MulAut.conj g * β ∧ Shape β p σ := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max (coxeterSystem Tag.D4).length
  obtain ⟨g,β,hU,hV,hα⟩ :=
    (exceptional_ordinary_Sylow_opposition Tag.D4 F (ringChar F) w₀ hw₀).2.2.2.2.2 α
  have hA : β ∈ unipotentPairAut Tag.D4 F := ⟨hU,hV⟩
  obtain ⟨π,hπ⟩ := exists_perm_map_simple hA
  obtain ⟨p,hp⟩ := arms_of_cartan π (cartan_perm_eq_D4 (K := F) (fun i => (hπ i).1))
  change π = armPerm p at hp
  subst π
  have hζ : β * (graph e p)⁻¹ ∈ rootPairAut Tag.D4 F := by
    refine mem_rootPairAut.2 fun i => ?_
    obtain ⟨j,rfl⟩ := (armPerm p).surjective i
    constructor
    · have hx := map_simplePosSubgroup_of_adjX (f := fun c => c) Function.surjective_id
        (h.graphX p j)
      rw [map_toMonoidHom_mul_mulAut, map_inv_toMonoidHom_of_map_eq hx, (hπ j).1]
    · have hy := map_simpleNegSubgroup_of_adjY (f := fun c => c) Function.surjective_id
        (h.graphY p j)
      rw [map_toMonoidHom_mul_mulAut, map_inv_toMonoidHom_of_map_eq hy, (hπ j).2]
  obtain ⟨d,hd,-⟩ :=
    (ordinary_Chevalley_root_pair_common_field_parameter Tag.D4 F).1 _ hζ
  refine ⟨g,β,p,d.2,hα,fun i => d.1 (armPerm p i), fun i t => ?_⟩
  have eq (z : G F) : β z = (β * (graph e p)⁻¹) (graph e p z) := by
    rw [MulAut.mul_apply, MulAut.inv_apply_self]
  rw [eq, h.graphX, (hd _).1, eq, h.graphY, (hd _).2.1]
  exact ⟨rfl,rfl⟩

end Doro.Imported.Split
