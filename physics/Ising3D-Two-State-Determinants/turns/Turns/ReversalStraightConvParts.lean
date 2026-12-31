import Turns.ReversalStraightConvSpecial
import Turns.ReversalStraightConvEta
import Turns.ReversalStraightConvSelect
import Turns.ReversalStraightConvTest
import Turns.ReversalStraightConvPhase
import Turns.ReversalStraightConvWindow

/-!
# Coefficients of a first variation at every radial order

The grading count is the sum of the two radial degrees and the moment
index, plus one for the first variation. The ρ marker already supplies
one factor for each moment and each explicit shift. Taking its remaining
coefficient therefore gives a finite double antidiagonal.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Pole.Explicit Finset
open RepeatDegree

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def part (p E q : R) (k u a b : ℕ) : R :=
  coeff b (coeff 1 (coeff (k+(u+a))
    (piece 1 0 (C X) 0 (X * C (C p)) (X * C (C E)) (X * C (C q)) 1 u (a+b+1) a)))

theorem row_parts (p E q : R) (r k : ℕ) :
    coeff k (Turns.Projection.Mixed.row 1 0 p E q 1 (1,0,r)) =
      ∑ nu ∈ antidiagonal r, ∑ ab ∈ antidiagonal nu.1, part p E q k nu.2 ab.1 ab.2 := by
  rw [row_coeff, coeff_nonnegative, map_sum, map_sum, ← sum_window r (part p E q k)]
  refine sum_congr rfl fun i hi => ?_
  rw [← map_pow, coeff_C_mul, coeff_X_pow_mul']
  split
  · rename_i hh
    have h : i.1.1 = i.2 + (r-move i) + 1 := by
      rw [index_iff] at hi
      unfold move at hh ⊢
      omega
    rw [h]
    rfl
  · rfl

theorem part_test (p E q : R) (k u a b : ℕ) :
    part p E q k u a b =
      test R 1 u (coeff (k+(u+a)) (select (eta 1 (prodLog p E q)) (a+b+1) a b)) := by
  rw [part, piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose]
  apply Eq.symm
  refine test_coeff _ _ 1 u a b ?_
  intro e s
  rw [select_coeff, eta_coeff]
  rfl

end Turns.Reversal.Straight.First.Face.Linear
