import Turns.CycleRowPacked

/-! # Interpolation nodes for the cyclic walk check

Eight distinct quadratic monomials replace d. Fifteen nonempty
subset sums of the remaining linear variables replace c.
-/

namespace Turns.CycleRow.Fast
open Residue (Poly)
open MvPolynomial (X)

noncomputable def Q : Fin 8 → Poly :=
  ![(X .a : Poly) ^ 2,
    (X .a : Poly) * (X .b : Poly),
    (X .b : Poly) ^ 2,
    (X .a : Poly) * (X .x : Poly),
    (X .b : Poly) * (X .x : Poly),
    (X .x : Poly) ^ 2,
    (X .a : Poly) * (X .y : Poly),
    (X .b : Poly) * (X .y : Poly)]

noncomputable def L : Fin 15 → Poly :=
  ![(X .a : Poly),
    (X .b : Poly),
    (X .a : Poly) + (X .b : Poly),
    (X .x : Poly),
    (X .a : Poly) + (X .x : Poly),
    (X .b : Poly) + (X .x : Poly),
    (X .a : Poly) + (X .b : Poly) + (X .x : Poly),
    (X .y : Poly),
    (X .a : Poly) + (X .y : Poly),
    (X .b : Poly) + (X .y : Poly),
    (X .a : Poly) + (X .b : Poly) + (X .y : Poly),
    (X .x : Poly) + (X .y : Poly),
    (X .a : Poly) + (X .x : Poly) + (X .y : Poly),
    (X .b : Poly) + (X .x : Poly) + (X .y : Poly),
    (X .a : Poly) + (X .b : Poly) + (X .x : Poly) + (X .y : Poly)]

def quad (B w : ℕ) (i : Fin 8) : Slot :=
  ![times (a B w) (a B w),
    times (a B w) (b B w),
    times (b B w) (b B w),
    times (a B w) (x B w),
    times (b B w) (x B w),
    times (x B w) (x B w),
    times (a B w) (y B w),
    times (b B w) (y B w)] i

def lin (B w : ℕ) (i : Fin 15) : Slot :=
  ![a B w,
    b B w,
    plus (a B w) (b B w),
    x B w,
    plus (a B w) (x B w),
    plus (b B w) (x B w),
    plus (plus (a B w) (b B w)) (x B w),
    y B w,
    plus (a B w) (y B w),
    plus (b B w) (y B w),
    plus (plus (a B w) (b B w)) (y B w),
    plus (x B w) (y B w),
    plus (plus (a B w) (x B w)) (y B w),
    plus (plus (b B w) (x B w)) (y B w),
    plus (plus (plus (a B w) (b B w)) (x B w)) (y B w)] i

theorem quad_valid (B w : ℕ) (i : Fin 8) : Rep B w 2 (quad B w i) (Q i) := by
  fin_cases i
  · simp only [Q, pow_two]
    exact (rep_a B w).times (rep_a B w)
  · exact (rep_a B w).times (rep_b B w)
  · simp only [Q, pow_two]
    exact (rep_b B w).times (rep_b B w)
  · exact (rep_a B w).times (rep_x B w)
  · exact (rep_b B w).times (rep_x B w)
  · simp only [Q, pow_two]
    exact (rep_x B w).times (rep_x B w)
  · exact (rep_a B w).times (rep_y B w)
  · exact (rep_b B w).times (rep_y B w)

theorem lin_valid (B w : ℕ) (j : Fin 15) : Rep B w 1 (lin B w j) (L j) := by
  fin_cases j
  · exact rep_a B w
  · exact rep_b B w
  · exact (rep_a B w).plus (rep_b B w)
  · exact rep_x B w
  · exact (rep_a B w).plus (rep_x B w)
  · exact (rep_b B w).plus (rep_x B w)
  · exact ((rep_a B w).plus (rep_b B w)).plus (rep_x B w)
  · exact rep_y B w
  · exact (rep_a B w).plus (rep_y B w)
  · exact (rep_b B w).plus (rep_y B w)
  · exact ((rep_a B w).plus (rep_b B w)).plus (rep_y B w)
  · exact (rep_x B w).plus (rep_y B w)
  · exact ((rep_a B w).plus (rep_x B w)).plus (rep_y B w)
  · exact ((rep_b B w).plus (rep_x B w)).plus (rep_y B w)
  · exact (((rep_a B w).plus (rep_b B w)).plus (rep_x B w)).plus (rep_y B w)

end Turns.CycleRow.Fast
