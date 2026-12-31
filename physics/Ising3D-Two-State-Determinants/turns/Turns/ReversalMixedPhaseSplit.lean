import Turns.ReversalProjectionRows

/-!
# Splitting the order-two row

With one power of η and one of ρ, only three contributions survive.
The two terms involving a Laurent shift start at positive thermal order.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries Turns.Reversal.ProjectionMoments Turns.Projection.Jet
open Pole.Explicit Turns.RepeatDegree Turns.Projection.Mixed

variable {R : Type*} [CommRing R]

theorem window_two (f : Idx → R) :
    ∑ i ∈ window 2, f i =
      f ⟨(0,2),0⟩ + f ⟨(1,1),0⟩ + f ⟨(1,1),1⟩ +
        f ⟨(2,0),0⟩ + f ⟨(2,0),1⟩ + f ⟨(2,0),2⟩ := by
  rw [window,Finset.sum_sigma,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ]
  ring

theorem shift_two (a : R⟦X⟧⟦X⟧) :
    coeff 1 (coeff 1 (C X ^ 2 * a)) = 0 := by
  rw [← map_pow,coeff_C_mul,pow_two,mul_assoc,coeff_one_mul]
  simp

theorem shift_one (a : R⟦X⟧⟦X⟧) :
    coeff 1 (coeff 1 (C X * a)) = coeff 1 (PowerSeries.map constantCoeff a) := by
  rw [coeff_C_mul,coeff_map,coeff_one_mul]
  simp

variable [Algebra ℚ R]

def br (B P Q : R) :=
  slice 1 (slice 1 (piece 1 (C (C B)) (C X) 0 (X*C (C P)) X (X*C (C Q)) 1 0 2 0))

def ba (B P Q : R) :=
  slice 1 (piece 1 (C B) 0 0 (X*C P) X (X*C Q) 1 0 2 1)

def bi (B P Q : R) :=
  slice 1 (piece 1 (C B) 0 0 (X*C P) X (X*C Q) 1 1 1 0)

theorem row_packed (B P Q : R) :
    row 1 B P 1 Q 1 (1,0,1) =
      slice 1 (slice 1 (nonnegative 1 (C (C B)) (C X) 0
        (X*C (C P)) X (X*C (C Q)) 2 1)) := by
  let ψ := PowerSeries.map (constantCoeff (R := R⟦X⟧))
  have he : PowerSeries.map ψ (packed 1 B P 1 Q 2 1) =
      nonnegative 1 (C (C B)) (C X) 0 (X*C (C P)) X (X*C (C Q)) 2 1 := by
    rw [packed,origin_map]
    simp [ψ]
  rw [← he]
  ext1 n
  simp only [row,slice_coeff,coeff_map,ψ,coeff_zero_eq_constantCoeff_apply]

theorem row_split (B P Q : R) (n : ℕ) :
    coeff n (row 1 B P 1 Q 1 (1,0,1)) =
      coeff n (br B P Q) + coeff (n+1) (ba B P Q) + coeff (n+1) (bi B P Q) := by
  rw [row_packed,slice_coeff,slice_coeff,coeff_nonnegative,window_two]
  simp only [move,Nat.add_zero,Nat.zero_add,map_add,pow_zero,one_mul,pow_one]
  simp only [show 1+1=2 from rfl,shift_two,shift_one,← coeff_map,
    piece_map,br,ba,bi,slice_coeff,map_C,map_X,constantCoeff_C,constantCoeff_X,
    map_mul,map_zero,map_one]
  ring

theorem row_shift (B P Q : R) (ha : constantCoeff (ba B P Q) = 0)
    (hi : constantCoeff (bi B P Q) = 0) :
    X * row 1 B P 1 Q 1 (1,0,1) = X * br B P Q + ba B P Q + bi B P Q := by
  ext1 n
  cases n with
  | zero => simp [ha,hi]
  | succ n =>
    rw [coeff_succ_X_mul,map_add,map_add,coeff_succ_X_mul,row_split]

end Turns.ReversalMixed.Phase
