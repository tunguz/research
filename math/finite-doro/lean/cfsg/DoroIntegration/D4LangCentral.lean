-- Adapted from AxiomMath/CFSG, LieType/Chevalley/LangFiniteRootCentralizer.lean,
-- Apache-2.0. Specialize the interpolation proof to type D₄ in all characteristics.
import DoroIntegration.D4LangTwist
import CFSG.LieType.Chevalley.LangFiniteRootCentralizer

/-!
# The finite D₄ root group has trivial centralizer on geometric points

In type D₄ the simple-root matrices have degree at most two. Three distinct
parameters suffice to extend commutation to the geometric root subgroups.
In particular this works over a finite field of square order in characteristic two.
-/

namespace Doro.Imported.D4Lang

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem incl_centralizer {K L : Type} [Field K] [Finite K] [Field L] (ι : K →+* L)
    (hK : 2 < Nat.card K) (x : adjointGroup .D4 L)
    (h : ∀ t : adjointGroup .D4 K, x * incl ι t = incl ι t * x) : x = 1 := by
  let _ := Fintype.ofFinite K
  have hd : entryDegreeBound Tag.D4 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    exact hK
  let z := (x.val : Module.End L (RootModule .D4 L))
  have hx (i : Fin Tag.D4.rank) (c : K) :
      z * xOp .D4 L i (ι c) = xOp .D4 L i (ι c) * z := by
    have ht := h (xElement (τ := .D4) i c)
    rw [incl_x] at ht
    exact congrArg (fun g : adjointGroup .D4 L => g.val.val) ht
  have hy (i : Fin Tag.D4.rank) (c : K) :
      z * yOp .D4 L i (ι c) = yOp .D4 L i (ι c) * z := by
    have ht := h (yElement (τ := .D4) i c)
    rw [incl_y] at ht
    exact congrArg (fun g : adjointGroup .D4 L => g.val.val) ht
  let m : ModGL Tag.D4 L := x.val
  have hz : adjointGroup .D4 L ≤ Subgroup.centralizer {m} := by
    rw [adjointGroup, Subgroup.closure_le]
    rintro g ⟨i,c,hg | hg⟩ <;>
      refine Subgroup.mem_centralizer_singleton_iff.2 (Units.ext ?_) <;>
      rw [Units.val_mul, Units.val_mul, hg] <;> symm
    · refine commute_of_polynomial_entries (F := xOp .D4 L i) (fun a b => ?_)
        z ι ι.injective hd (hx i) c
      obtain ⟨p,_,hp,_,hpq⟩ := exists_entry_polynomial (R := L) Tag.D4 i a b
      exact ⟨p,hp,fun t => (hpq t).1⟩
    · refine commute_of_polynomial_entries (F := yOp .D4 L i) (fun a b => ?_)
        z ι ι.injective hd (hy i) c
      obtain ⟨_,q,_,hq,hpq⟩ := exists_entry_polynomial (R := L) Tag.D4 i a b
      exact ⟨q,hq,fun t => (hpq t).2⟩
  have hc : x ∈ Subgroup.center (adjointGroup .D4 L) :=
    Subgroup.mem_center_iff.mpr fun g =>
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hz g.property))
  rwa [center_adjointGroup_eq_bot_field,Subgroup.mem_bot] at hc

end Doro.Imported.D4Lang
