import Turns.ReversalNormPoints
import Turns.ReversalWalkTensorScale

/-!
# Exclusion of the seven isolated normalized residues at three

Here the pressure constraint is imposed on the actual tensor determinant.
The nonzero rescaling in the residue field comes from the coordinate r.
The physical scaling parameter s can vanish in that field.
-/
noncomputable section
namespace Turns.ReversalNorm
open ReversalTensor PowerSeries LaurentNorm

theorem exclude_isolated {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {F : Type*} [Field F] [CharP F 3] {p : Fin 8 → R} {s : R}
    (ρ : R →+* F) (hm : Euler.PressureRows s (V (series (restore p))))
    (hs : (∃ e : ℕ, (3 : R) ∣ s ^ e) ∨ ρ s ≠ 0)
    (hi : Reversal.Poles.Isolated (ρ ∘ p)) : False := by
  obtain ⟨j,t,ht,he⟩ := normalize_point hi
  refine exclude_scaled ρ hm (normSeries_constant _) (solves (constant_series (restore p))).eq
    hs ht (point_norm j) (normSeries_constant _) ?_
  rw [map_norm_series, he, ← scaled_series, normSeries_scaled t (constant_series _)]

end Turns.ReversalNorm
