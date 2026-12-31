import Turns.ReversalProjectionRows

/-!
# The zero-radius specialization of the first face

At ρ = 0 every positive shift vanishes. The sole surviving index has
moment degree and explicit shift both zero. Extracting the corresponding
constant coefficient commutes with the two remaining parameter slices.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries Turns.Projection ProjectionMoments.Pole.Explicit

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem zero_radius (ℓ q : R) (n m : ℕ) :
    nonnegative 1 0 0 ℓ 0 0 q n m = piece 1 0 0 ℓ 0 0 q m 0 n 0 := by
  ext1 j
  rw [coeff_nonnegative,Finset.sum_eq_single (⟨(n,0),0⟩ : Idx)]
  · simp [move]
  · rintro ⟨⟨k,s⟩,a⟩ h hne
    rw [index_iff] at h
    have hm : move ⟨(k,s),a⟩ ≠ 0 := by
      intro hz
      dsimp only [move] at h hz
      exact hne (by rw [show k = n by omega,show s = 0 by omega,show a = 0 by omega])
    rw [zero_pow hm,zero_mul]
  · simp [index_iff]

theorem slice_zero (q : R) (a b : ℕ) :
    Mixed.row 1 0 0 0 q 1 (a,b,0) =
      Mixed.slice b (Mixed.slice a (piece 1 0 0 (C X) 0 0 (X*C (C q)) 1 0 (a+b) 0)) := by
  let ψ := PowerSeries.map (PowerSeries.map (constantCoeff (R:=R)))
  have he : PowerSeries.map ψ (Mixed.packed 1 0 0 0 q (a+b) 1) =
      piece 1 0 0 (C X) 0 0 (X*C (C q)) 1 0 (a+b) 0 := by
    rw [Mixed.packed,Jet.origin_map]
    simp [ψ,zero_radius]
  rw [← he]
  ext1 j
  simp only [Mixed.row,Nat.add_zero,Mixed.slice_coeff,coeff_map,ψ,coeff_zero_eq_constantCoeff_apply]

end Turns.Reversal.Straight.First.Face
