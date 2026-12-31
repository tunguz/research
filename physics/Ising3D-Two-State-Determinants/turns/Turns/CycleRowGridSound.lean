import Turns.CycleRowGrid
import Turns.CycleRowInterp

/-! # Soundness of an order-fourteen interpolation check -/

namespace Turns.CycleRow.Fast
open MvPolynomial (X)
open Residue (Poly)
open CycleFinite (rows)

set_option maxHeartbeats 1200000

theorem node_ok (i : Fin 8) (j : Fin 15) (h : grid i j = true) :
    σCD (L j) (Q i) (rooted X 14) = σCD (L j) (Q i) (rows 14) := by
  have hc : Rep 15 66 1 (lin 15 66 j) (σCD (L j) (Q i) (X .c)) := by
    rw [σCD_c]; exact lin_valid _ _ _
  have hd : Rep 15 66 2 (quad 15 66 i) (σCD (L j) (Q i) (X .d)) := by
    rw [σCD_d]; exact quad_valid _ _ _
  have he := evaluate_ok 15 66 14 _ _ (σCD (L j) (Q i))
    (σCD_a _ _) (σCD_b _ _) (σCD_x _ _) (σCD_y _ _) hc hd (by decide) (by decide)
  have hf := subPackRow_valid 15 66 14 _ _ (σCD (L j) (Q i))
    (σCD_a _ _) (σCD_b _ _) (σCD_x _ _) (σCD_y _ _) hc hd (by decide)
  have hdif := he.plus hf.neg
  simp only [grid, Bool.and_eq_true, Nat.blt_eq] at h
  have hz := Valid.vanish hdif (by decide) (by decide) h.1 h.2
  rwa [← sub_eq_add_neg, sub_eq_zero] at hz

end Turns.CycleRow.Fast
