import DoroIntegration.Screen

/-! # Involution classes and diagonal automorphisms

The quotient map from the outer group to the field and diagram automorphisms
takes values in an abelian group. All that is needed of the diagonal kernel
is preservation of involution classes.
-/

namespace Doro.Imported

open CFSG.ComponentClassification.OuterAutomorphisms
open scoped commutatorElement

theorem entry_of_outer_stable {B C : Type} [Group B] [Group C] (e : B ≃* C)
    {A : Type} [Group A] (φ : Outer C →* A) (ha : ∀ a b : A, a * b = b * a)
    (h : ∀ a : MulAut C, (QuotientGroup.mk' (inner C)) a ∈ φ.ker →
      ∀ t : C, orderOf t = 2 → IsConj (a t) t) : Entry B := by
  right
  intro r s _ he t ht
  let f := (φ.comp (QuotientGroup.mk' (inner C))).comp (MulAut.congr e).toMonoidHom
  have hr : f r = 1 := by
    calc
      f r = f ⁅s,r⁆ := congrArg f he.symm
      _ = 1 := by rw [map_commutatorElement, commutatorElement_def, ha (f s) (f r)]
                  group
  have hc := h (MulAut.congr e r) hr (e t) ((e.orderOf_eq _).trans ht)
  change IsConj (e (r (e.symm (e t)))) (e t) at hc
  rw [e.symm_apply_apply] at hc
  have hc' : IsConj (e.symm (e (r t))) (e.symm (e t)) := e.symm.toMonoidHom.map_isConj hc
  simpa only [e.symm_apply_apply] using hc'

theorem entry_of_diag_stable {B C : Type} [Group B] [Group C] (e : B ≃* C)
    {A : Type} [Group A] (φ : Outer C →* A) (ha : ∀ a b : A, a * b = b * a)
    {P : Type} [Group P] (d : P →* MulAut C)
    (ker : φ.ker = ((QuotientGroup.mk' (inner C)).comp d).range)
    (h : ∀ u : P, ∀ t : C, orderOf t = 2 → IsConj (d u t) t) : Entry B := by
  apply entry_of_outer_stable e φ ha
  intro a ha t ht
  rw [ker] at ha
  obtain ⟨u, hu⟩ := ha
  have eq : (QuotientGroup.mk' (inner C)) (a * (d u)⁻¹) = 1 := by
    rw [map_mul, map_inv, ← hu, MonoidHom.comp_apply, mul_inv_cancel]
  obtain ⟨g,hg⟩ := (QuotientGroup.eq_one_iff _).mp eq
  have ag : a = MulAut.conj g * d u := by rw [hg, inv_mul_cancel_right]
  rw [ag]
  exact (isConj_iff.mpr ⟨g,rfl⟩).symm.trans (h u t ht)

/-- An element fixed up to a rational conjugation by a diagonal element is
fixed up to derived-group conjugation, provided the diagonal element
centralizes the conjugate. -/
theorem conj_via_commuting_conjugate {G : Type} [Group G] {d x h : G}
    (hc : Commute d (h*x*h⁻¹)) :
    ⁅d,h⁻¹⁆ * x * ⁅d,h⁻¹⁆⁻¹ = d*x*d⁻¹ := by
  calc
    _ = d * h⁻¹ * (d⁻¹ * (h*x*h⁻¹) * d) * h * d⁻¹ := by
          rw [commutatorElement_def]
          group
    _ = d*x*d⁻¹ := by rw [hc.inv_left.eq]; group

end Doro.Imported
