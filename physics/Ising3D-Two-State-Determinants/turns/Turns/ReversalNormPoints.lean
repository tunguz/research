import Turns.ReversalNormBridge
import Turns.ReversalNormCalcBridge
import Turns.ReversalPolesCharts
import Turns.LaurentNormLaw
import Turns.ReversalWalkTensorNorm

/-!
# Isolated points and all of their weighted scalings

Combine the calculation of the seven lifts with the classification in
the chart r = 1. All evaluations below use the unaltered tensor determinant.
-/
noncomputable section
namespace Turns.ReversalNorm
open ReversalTensor PowerSeries LaurentNorm

variable {F : Type*} [Field F] [CharP F 3]

/-- All four coefficients in all seven rows follow from the logarithmic
derivative calculation of the integer lift. -/
theorem point_norm (j : Fin 7) :
    IsolatedNorm j (normSeries (series (restore (point j : Fin 8 → F)))) :=
  norm_row F j (ghost_liftDet j)

private theorem coordinates {q : Fin 8 → F} {j : Fin 7}
    (hr : q 2 = 1) (hp : Reversal.IsPoint j (q 0) (q 1) (q 4) (q 5) (q 6))
    (hd : q 3 = q 6 ^ 2 - q 4 ^ 2 - q 4 - 1) (hi : q 7 = q 1 ^ 2 + q 4) :
    q = point j := by
  fin_cases j <;>
    simp [Reversal.IsPoint] at hp <;>
    obtain ⟨ha,hb,he,hg,hh⟩ := hp <;>
    funext i <;> fin_cases i <;>
    simp [hr, hd, hi, ha, hb, he, hg, hh, point] <;> grind

open Reversal.Poles in
theorem normalize_point {p : Fin 8 → F} (h : Isolated p) :
    ∃ j : Fin 7, ∃ t : F, t ≠ 0 ∧
      p = fun i : Fin 8 => t ^ (if i.val < 3 then 1 else 2 : ℕ) * point j i := by
  obtain ⟨hr,j,hp,hd,hi⟩ := h
  let q := fun i : Fin 8 => p i / p 2 ^ Reversal.Poles.weight i
  have eq : q = point j := by
    apply coordinates
    · simpa [q, Reversal.Poles.weight] using div_self hr
    · simpa [q, Reversal.Poles.weight] using hp
    · simp only [q, Reversal.Poles.weight, show ¬ (3 : Fin 8).val < 3 by decide,
        show ¬ (6 : Fin 8).val < 3 by decide, show ¬ (4 : Fin 8).val < 3 by decide,
        ↓reduceIte, hd]
      field_simp
    · simp [q, Reversal.Poles.weight, hi]
      field_simp
  refine ⟨j,p 2,hr,?_⟩
  rw [← eq]
  exact funext fun i => (mul_div_cancel₀ (p i) (pow_ne_zero (Reversal.Poles.weight i) hr)).symm

/-- At either scale the isolated norm is impossible, even after
an arbitrary nonzero rescaling of the series. -/
theorem exclude_scaled {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {s : R} {A W : PowerSeries R} (ρ : R →+* F)
    (hm : Euler.PressureRows s W) (hA : constantCoeff A = 1) (hv : W * A = X * derivative A)
    (hs : (∃ e : ℕ, (3 : R) ∣ s ^ e) ∨ ρ s ≠ 0)
    {j : Fin 7} {t : F} (ht : t ≠ 0) {N : PowerSeries F}
    (hn : IsolatedNorm j N) (hc : constantCoeff N = 1)
    (he : PowerSeries.map ρ A = PowerSeries.rescale t N) : False := by
  have he' : PowerSeries.rescale t⁻¹ (PowerSeries.map ρ A) = N := by
    rw [he, rescale_rescale]
    simp [ht]
  rcases hs with ⟨e,h⟩ | h
  · exact hn.ne_one (by rw [← he', hm.pole_reduction ρ hA hv h, map_one])
  obtain ⟨a,b,_,hb,hw⟩ := hm
  have hp := Euler.powers_of_logDerivative (Euler.scaledUnit_derivative s) hv
    (Euler.scaledUnit_one s) hA hw
  have hk : PowerSeries.rescale t⁻¹ (PowerSeries.map ρ (Euler.scaledUnit s)) =
      Euler.scaledUnit (ρ s * t⁻¹) := by
    rw [Euler.map_scaledUnit, Euler.scaledUnit, rescale_rescale, Euler.scaledUnit]
  apply hn.unit hc (mul_ne_zero h (inv_ne_zero ht)) (a := a) hb
  rcases hp with hp | hp
  · left
    simpa only [map_pow, hk, he'] using!
      congrArg (PowerSeries.rescale t⁻¹) (congrArg (PowerSeries.map ρ) hp)
  · right
    simpa only [map_pow, map_mul, map_one, hk, he'] using!
      congrArg (PowerSeries.rescale t⁻¹) (congrArg (PowerSeries.map ρ) hp)

end Turns.ReversalNorm
