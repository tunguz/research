import DoroIntegration.D4LangAction
import DoroIntegration.D4LangField
import DoroIntegration.D4LangPins
import DoroIntegration.D4LangPoints
import DoroIntegration.D4LangCentral

/-!
# Graph–field involutions of the projective split D₄ model

Extend the field to its algebraic closure. The automorphism τ on the
adjoint group there combines the transposition of arms zero and one with
the half-degree Frobenius. Its square fixes exactly the points inducing
inner-diagonal automorphisms. Twisted Lang surjectivity then gives the
conjugator, and the cocycle condition forces it back into the fixed group.
-/

namespace Doro.Imported

open Doro.D4 D4Lang CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.LieType.AlgebraicGroups

variable {K : Type} [Field K] [Finite K] {Φ : Subgroup (MulAut (Projective K))}
variable (D : OuterData K Φ) (e : Projective K ≃* adjointGroup .D4 K)
    (hx : ∀ n t, e (projectivePin n false t) = xElement (τ := .D4) (pinIndex n) t)
    (hy : ∀ n t, e (projectivePin n true t) = yElement (τ := .D4) (pinIndex n) t)
    (hin : ∀ a, a ∈ D.inndiag ↔ ∃ g d,
      MulAut.congr e a = MulAut.conj g * rootDiagAut .D4 K d)
include hx hy hin

theorem langData_of_pins (f : MulAut (Projective K)) (hf : f ∈ Φ)
    (hn : f ≠ 1) (hs : f*f = 1) : LangData D.inndiag (graphReflection K * f) := by
  obtain ⟨p, k, hp, hk, hK, hpin⟩ := half_power f (D.field_action f hf) hn hs e hx
  have hsize : 2 < Nat.card K := by
    have hle := Nat.pow_le_pow_left hp.two_le (k+k)
    have h4 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ k+k by omega)
    omega
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP K p := CFSG.LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic hp (by omega) hK
  let _ : CharP L p := charP_of_injective_algebraMap ι.injective p
  let j : Projective K → adjointGroup .D4 L := fun t => incl ι (e t)
  have act : ∀ (a : MulAut (Projective K)) g d,
      MulAut.congr e a = MulAut.conj g * rootDiagAut .D4 K d →
      ∀ t, j (a t) = point ι g d * j t * (point ι g d)⁻¹ := by
    intro a g d ha t
    have h : e (a t) = (MulAut.conj g * rootDiagAut .D4 K d) (e t) := by
      rw [← ha, MulAut.congr_apply, MulEquiv.trans_apply, e.symm_apply_apply, MulEquiv.trans_apply]
    exact (congrArg (incl ι) h).trans (point_action ι g d (e t))
  apply langData_of_action D.inndiag _ (D4Lang.twist L p k) j
    ((incl_injective ι).comp e.injective) _ (twist_acts p k ι f hpin e hx hy)
  · intro a ha
    obtain ⟨g,d,h⟩ := (hin a).mp ha
    exact ⟨point ι g d, (fixed_iff_point p k hK _).mpr ⟨g,d,rfl⟩, act a g d h⟩
  · intro y hy
    obtain ⟨g,d,rfl⟩ := (fixed_iff_point p k hK y).mp hy
    obtain ⟨a,ha⟩ := (MulAut.congr e).surjective (MulAut.conj g * rootDiagAut .D4 K d)
    exact ⟨a,(hin a).mpr ⟨g,d,ha⟩,act a g d ha⟩
  · intro x
    obtain ⟨y,h⟩ := exists_eq_inv_mul_frobTwistAut p hk (reflectionMap L)
      (reflectionMap_normalizes L) x
    exact ⟨y,h.symm⟩
  · intro x h
    apply incl_centralizer ι hsize
    intro t
    obtain ⟨u,rfl⟩ := e.surjective t
    exact h u

theorem graphFieldClasses_of_pins : GraphFieldClasses D :=
  graphFieldClasses_of_lang D (langData_of_pins D e hx hy hin)

end Doro.Imported
