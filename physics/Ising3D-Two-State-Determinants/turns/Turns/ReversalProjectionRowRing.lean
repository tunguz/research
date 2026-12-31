import Turns.ReversalProjectionRows
import Turns.ReversalProjectionMomentsEta
import Turns.ReversalDecayIntegral

/-! # The integral Euler rows of the graded tensor -/
noncomputable section
namespace Turns.Projection.Mixed
open PowerSeries Turns.Reversal.ProjectionMoments Pole Pole.Explicit Turns.RepeatDegree

variable {R : Type*} [CommRing R]

private theorem c_mem {S : Subring R} {a : R} (ha : a ∈ S) : C a ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_C]
  split
  · exact ha
  · exact S.zero_mem

private theorem x_mem (S : Subring R) : X ∈ psRing S := by
  apply mem_psRing.mpr
  intro n
  rw [coeff_X]
  split
  · exact S.one_mem
  · exact S.zero_mem

theorem slice_deriv (d : ℕ) (F : R⟦X⟧⟦X⟧) :
    X * d⁄dX (slice d F) = slice d (X * d⁄dX F) := by
  ext1 n
  cases n with
  | zero => rw [slice_coeff]; simp
  | succ n =>
    rw [slice_coeff,coeff_succ_X_mul,coeff_succ_X_mul,coeff_derivative,coeff_derivative,
        slice_coeff,← Nat.cast_succ,← Nat.cast_succ,coeff_mul_natCast]

theorem slice_mem {S : Subring R} {F : R⟦X⟧⟦X⟧} (d : ℕ) (h : F ∈ psRing (psRing S)) :
    slice d F ∈ psRing S := by
  exact mem_psRing.mpr (fun n => by rw [slice_coeff]; exact mem_psRing.mp (mem_psRing.mp h n) d)

variable [Algebra ℚ R] (M B P E Q : R)

def eRow (m : ℕ) (i : Degree) := X * d⁄dX (row M B P E Q m i)

theorem eRow_zero (i : Degree) (m : ℕ) (hm : m ≤ 3) (hd : i.1 < m) :
    eRow M B P E Q m i = 0 := by
  have hz : row M B P E Q m i = 0 := by
    ext1 n
    rw [row,slice_coeff,slice_coeff,slice_coeff,packed,
      eta_order _ _ _ _ _ _ _ _ _ _ _ hm hd,map_zero,map_zero,map_zero]
  rw [eRow,hz,map_zero,mul_zero]

theorem eRow_mem (S : Subring R) (hM : M ∈ S) (hB : B ∈ S) (hp : P ∈ S)
    (he : E ∈ S) (hq : Q ∈ S) (m : ℕ) (i : Degree) :
    eRow M B P E Q m i ∈ psRing S := by
  let T := psRing (psRing (psRing S))
  rw [eRow,row,slice_deriv,slice_deriv,slice_deriv]
  refine slice_mem _ (slice_mem _ (slice_mem _ ?_))
  exact nonnegative_integral T (c_mem (c_mem (c_mem hM))) (c_mem (c_mem (c_mem hB)))
    (c_mem (c_mem (x_mem S))) (c_mem (x_mem (psRing S)))
    (T.mul_mem (x_mem _) (c_mem (c_mem (c_mem hp))))
    (T.mul_mem (x_mem _) (c_mem (c_mem (c_mem he))))
    (T.mul_mem (x_mem _) (c_mem (c_mem (c_mem hq)))) _ _

end Turns.Projection.Mixed
