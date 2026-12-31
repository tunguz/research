import Turns.ReversalProjectionMomentsExtract
import Turns.ReversalDecayDenominator

/-!
# The four pole sectors after the actual change a₀ = ρ/Y

For total order N split N = n+r, where n is the explicit parameter
degree and r is the power supplied by the moment functional. The
explicit a₀-degree j is bounded by n, so Yᴺ clears every Laurent shift.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Finset Decay

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable (M B ρ ℓ p E q : R)

abbrev Idx := (_ : ℕ × ℕ) × ℕ

def window (N : ℕ) : Finset Idx :=
  (antidiagonal N).sigma fun a => range (a.1+1)

def move (i : Idx) : ℕ := i.1.2 + i.2

theorem index_iff (N : ℕ) (i : Idx) :
    i ∈ window N ↔ i.1.1+i.1.2 = N ∧ i.2 ≤ i.1.1 := by
  simp [window]

theorem outside (m N : ℕ) (i : Idx) (h : i.1.1+i.1.2 = N) (ho : i ∉ window N) :
    piece M B ρ ℓ p E q m i.1.2 i.1.1 i.2 = 0 := by
  rw [index_iff, and_iff_right h, not_le] at ho
  exact piece_zero _ _ _ _ _ _ _ _ _ _ _ ho

theorem move_le (N : ℕ) (i : Idx) (hi : i ∈ window N) : move i ≤ N := by
  rw [index_iff] at hi
  unfold move
  omega

def cleared (N m : ℕ) : R⟦X⟧ :=
  ∑ i ∈ window N, X^(N-move i) * C (ρ^move i) * piece M B ρ ℓ p E q m i.1.2 i.1.1 i.2

def nonnegative (N m : ℕ) : R⟦X⟧ :=
  PoleGroup.tail N (cleared M B ρ ℓ p E q N m)

theorem coeff_nonnegative (N m a : ℕ) :
    coeff a (nonnegative M B ρ ℓ p E q N m) =
      ∑ i ∈ window N, ρ^move i * coeff (a+move i) (piece M B ρ ℓ p E q m i.1.2 i.1.1 i.2) := by
  rw [nonnegative, PoleGroup.coeff_tail, cleared, map_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := move_le _ i hi
  rw [mul_assoc, coeff_X_pow_mul', ite_eq_left (by omega),
    show a+N-(N-move i) = a+move i by omega, coeff_C_mul]

theorem cleared_local (N m : ℕ) (hm : m ≤ 3) :
    Localized (D M B m) (cleared M B ρ ℓ p E q N m) := by
  unfold cleared
  exact Localized.shifted (fun i _ => ⟨_,piece_regular _ _ _ _ _ _ _ _ _ _ _ hm⟩) _ _

theorem nonnegative_local (N m : ℕ) (hm : m ≤ 3) :
    Localized (D M B m) (nonnegative M B ρ ℓ p E q N m) :=
  (cleared_local _ _ _ _ _ _ _ N m hm).tail N

theorem sector (N : ℕ) :
    let g := nonnegative M B ρ ℓ p E q N
    Projection.Sector M B (g 0) (g 1) (g 2) (g 3) :=
  sector_of_localized (nonnegative_local M B ρ ℓ p E q N)

theorem sector_euler (N : ℕ) :
    let g := fun m => X * derivative (nonnegative M B ρ ℓ p E q N m)
    Projection.Sector M B (g 0) (g 1) (g 2) (g 3) :=
  sector_of_euler (nonnegative_local M B ρ ℓ p E q N)

end Turns.Reversal.ProjectionMoments.Pole.Explicit
