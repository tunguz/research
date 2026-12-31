import Turns.ReversalProjectionRows
import Turns.ReversalStraightConvSafe

/-!
# Specialization and the tail of the straight linear row

The ℓ-degree is zero, so applying its constant-coefficient map commutes
with projection. The η and ρ coefficients are retained. Removing any
finite prefix of the thermal coefficients preserves a simple pole.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Pole.Explicit Finset
variable {R : Type*} [CommRing R]

theorem row_coeff [Algebra ℚ R] (p E q : R) (r k : ℕ) :
    coeff k (Turns.Projection.Mixed.row 1 0 p E q 1 (1,0,r)) =
      coeff r (coeff 1 (coeff k (nonnegative 1 0 (C X) 0 (X*C (C p))
        (X*C (C E)) (X*C (C q)) (1+0+r) 1))) := by
  let ψ : R⟦X⟧⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧ := PowerSeries.map constantCoeff
  have he : PowerSeries.map ψ (Turns.Projection.Mixed.packed 1 0 p E q (1+0+r) 1) =
      nonnegative 1 0 (C X) 0 (X*C (C p)) (X*C (C E)) (X*C (C q)) (1+0+r) 1 := by
    rw [Turns.Projection.Mixed.packed,Turns.Projection.Jet.origin_map]
    simp [ψ]
  rw [← he]
  simp only [Turns.Projection.Mixed.row,Turns.Projection.Mixed.slice_coeff,
    coeff_map,ψ,coeff_zero_eq_constantCoeff_apply]

theorem poly_tail (r : ℕ) (f g : R⟦X⟧)
    (h : ∀ k, coeff k f = coeff (k+r) g) (hg : Pole.Poly (g*(1-X))) :
    Pole.Poly (f*(1-X)) := by
  obtain ⟨n,hn⟩ := hg
  refine ⟨n,?_⟩
  rintro (_|k) hk
  · omega
  have ht := hn (k+r+1) (by omega)
  rw [mul_sub,mul_one,map_sub,coeff_succ_mul_X] at ht ⊢
  rwa [h,h,show k+1+r = k+r+1 by omega]

end Turns.Reversal.Straight.First.Face.Linear
