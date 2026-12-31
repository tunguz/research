import Turns.ReversalDecayDenominator

/-! # Descent of the shifted, grouped Euler derivatives -/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open scoped PowerSeries Polynomial
open Decay PowerSeries

variable {R S ι : Type*} [CommRing R] [CommRing S]
    {M B : R} {f : ℕ → R⟦X⟧}
    {s : Finset ι} {u : ℕ → ι → S⟦X⟧}

theorem sector_of_shifted_euler (φ : R →+* S) (hinj : Function.Injective φ)
    (hu : ∀ m ≤ 3, ∀ i ∈ s, Localized (D (φ M) (φ B) m) (u m i))
    (e : ι → ℕ) (a : ι → S) (N : ℕ)
    (hf : ∀ m ≤ 3, PowerSeries.map φ (f m) =
      X * d⁄dX (PoleGroup.tail N (∑ i ∈ s, X ^ e i * C (a i) * u m i))) :
    Projection.Sector M B (f 0) (f 1) (f 2) (f 3) := by
  apply sector_of_map (f := f) φ hinj
  intro m hm
  rw [hf m hm]
  exact ((Localized.shifted (hu m hm) e a).tail N).euler

theorem zero_of_shifted_euler (φ : R →+* S) (hinj : Function.Injective φ)
    {m : ℕ} (hu : ∀ i ∈ s, u m i = 0)
    (e : ι → ℕ) (a : ι → S) (N : ℕ)
    (hf : PowerSeries.map φ (f m) =
      X * d⁄dX (PoleGroup.tail N (∑ i ∈ s, X ^ e i * C (a i) * u m i))) :
    f m = 0 := by
  apply PowerSeries.map_injective φ hinj
  have h0 : PoleGroup.tail N (0 : S⟦X⟧) = 0 := by ext n; rw [PoleGroup.coeff_tail,map_zero,map_zero]
  rw [hf,Finset.sum_eq_zero (fun i hi => by rw [hu i hi,mul_zero]),h0,map_zero,mul_zero,map_zero]

end Turns.Reversal.ProjectionMoments.Pole
