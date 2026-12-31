import Turns.ReversalMixedRationalInterp
import Turns.ReversalMixedRationalTest

/-!
# Polynomial sampling of the principal coefficients

The ring of polynomial functions on the sampled points is a subring
of their product. We invert the required units in this subring and split
there, before evaluating on any of the samples. The same polynomial
therefore matches a given principal coefficient at all points exactly.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit.Interp
open scoped PowerSeries Polynomial
open Decay Decay.PoleGroup

variable {R k : Type*} [CommRing R] [Nontrivial R] [Field k]

private theorem transport {A B : Type*} [CommRing A] [CommRing B] (e : A →+* B)
    {a b : A} {F : PowerSeries A} (hf : Localized (factor a * factor b) F) :
    Localized (factor (e a) * factor (e b)) (PowerSeries.map e F) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,by simpa [factor] using hd.map e⟩

private theorem lift {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (e : A →+* B) (he : Function.Surjective e) (G : PoleGroup R)
    {a b : A} (ha : IsUnit (e a)) (hab : IsUnit (e a - e b))
    {F : PowerSeries A} (hf : Localized (factor a * factor b) F) (n : ℕ) :
    ∃ p : A, ∀ π : B →+* R, factor (π (e a)) ∈ G.pole → factor (π (e b)) ∈ G.away →
      π (e p) = PowerSeries.coeff n (G.test (PowerSeries.map (π.comp e) F)) := by
  obtain ⟨t,ht⟩ := uniform_test ha hab (transport e hf) G
  obtain ⟨p,hp⟩ := he (PowerSeries.coeff n t)
  refine ⟨p,?_⟩
  intro π h₁ h₂
  have h : PowerSeries.map (π.comp e) F = PowerSeries.map π (PowerSeries.map e F) := by
    ext1 j
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map]
    rfl
  rw [h,ht π h₁ h₂,PowerSeries.coeff_map,hp]

theorem interpolate (φ : R →+* k) (hφ : ∀ a, φ a ≠ 0 → IsUnit a) {ξ : k} (hξ : ξ ≠ 0)
    {s : Set (R × R × R)} (hs : s.Finite) {a b : Tri R}
    (ha : ∀ x y z, (x,y,z) ∈ s → φ (subst x y z a) = ξ)
    (hb : ∀ x y z, (x,y,z) ∈ s → φ (subst x y z b) ≠ ξ)
    {F : PowerSeries (Tri R)} (hf : Localized (factor a * factor b) F) (n : ℕ) :
    ∃ p : Tri R, ∀ x y z, (x,y,z) ∈ s → subst x y z p =
      PowerSeries.coeff n ((ofResidue φ hφ hξ).test (PowerSeries.map (subst x y z) F)) := by
  by_cases h : s.Nonempty
  case neg => exact ⟨0,fun x y z hx => (h ⟨_,hx⟩).elim⟩
  let _ : Nonempty s := h.to_subtype
  have h₁ : IsUnit (reduceAt s a) := unit hs fun x y z hx =>
    hφ _ (by rw [ha x y z hx]; exact hξ)
  have h₂ : IsUnit (reduceAt s a - reduceAt s b) := by
    rw [← map_sub]
    exact unit hs fun x y z hx => hφ _ (by
      rw [map_sub,map_sub,sub_ne_zero,ha x y z hx]
      exact Ne.symm (hb x y z hx))
  obtain ⟨p,hp⟩ := lift (reduceAt s) (onto s) (ofResidue φ hφ hξ) h₁ h₂ hf n
  refine ⟨p,?_⟩
  intro x y z hx
  let i : s := ⟨(x,y,z),hx⟩
  have ht := hp (readAt i) (factor_mem φ hφ hξ (ha x y z hx))
    (factor_away φ hφ hξ (hb x y z hx))
  rw [readAt_apply,readAt_comp] at ht
  exact ht

end Turns.ReversalMixed.Implicit.Interp
