import Turns.ReversalDecayDenominator
import Turns.ReversalProjectionInfinity

/-!
# A uniform split into the two factors

Splitting once over the coefficient ring yields the same expansion
at infinity as first changing coefficients and then splitting, as long
as the two denominator factors remain separated. Arbitrary powers of the
denominators are allowed.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit.Interp

open scoped PowerSeries Polynomial
open Polynomial Decay Decay.PoleGroup Projection

variable {S : Type*} [CommRing S] [Nontrivial S]

theorem uniform_test {a b : S} (ha : IsUnit a) (hab : IsUnit (a-b))
    {f : S⟦X⟧} (hf : Localized (factor a * factor b) f)
    {R : Type*} [CommRing R] [Nontrivial R] (G : PoleGroup R) :
    ∃ t : S⟦X⟧, ∀ e : S →+* R, factor (e a) ∈ G.pole → factor (e b) ∈ G.away →
      G.test (PowerSeries.map e f) = PowerSeries.map e t := by
  obtain ⟨n,h⟩ := hf
  rw [mul_pow] at h
  let H := ofFactors {a} {b} (by simpa using ha) (by simpa using hab)
  have hp : factor a ^ n ∈ H.pole :=
    H.pole.pow_mem (Submonoid.subset_closure ⟨a,rfl,rfl⟩) n
  have hq : factor b ^ n ∈ H.away :=
    H.away.pow_mem (Submonoid.subset_closure (Or.inr ⟨b,rfl,rfl⟩)) n
  have lead := H.lead _ hp
  obtain ⟨u,v,he,hu,hv⟩ := exists_split h (H.coprime _ hp _ hq) lead (H.base _ hp)
  obtain ⟨t,ht⟩ := Mirror.exists_of_proper hu lead
  refine ⟨t,?_⟩
  intro e h₁ h₂
  have hp' : (factor a ^ n).map e ∈ G.pole := by
    simpa [PoleGroup.factor] using G.pole.pow_mem h₁ n
  have hq' : (factor b ^ n).map e ∈ G.away := by
    simpa [PoleGroup.factor] using G.away.pow_mem h₂ n
  have hamb : PowerSeries.map e f ∈ G.split.ambient :=
    G.ambient_iff.mpr ⟨_,hp',_,hq',by rw [← Polynomial.map_mul]; exact h.map e⟩
  have hl : PowerSeries.map e u ∈ G.split.left :=
    G.left_iff.mpr ⟨_,hp',hu.map lead e⟩
  have hr : PowerSeries.map e f - PowerSeries.map e u ∈ G.split.right := by
    rw [he,map_add,add_sub_cancel_left]
    exact G.right_iff.mpr ⟨_,hq',hv.map e⟩
  apply G.test_unique hamb
  rw [Test,G.part_of_split hl hr]
  exact ⟨_,hp',ht.map lead e⟩

end Turns.ReversalMixed.Implicit.Interp
