import Turns.CycleRowModel

/-! # One-dimensional projection of the walk channels -/

noncomputable section
namespace Turns.CycleRow
open Walk
open Residue (Var)
variable {R : Type*} [CommRing R]

/-- Closed-walk kernel after sending all positive rays to +1. -/
def line (T : Blocks R) : ℕ → State → State → ℤ → R
  | 0, i, j, d => if i = j ∧ d = 0 then 1 else 0
  | n + 1, i, j, d =>
    ∑ k : State, T i.1 k.1 i.2 k.2 *
      line T n k j (-(if i.1.2 then 1 else -1) + d)

def lineSuffix (z : Var → R) (t : Ray) : ℕ → Ray → ℤ → Channels R
  | 0, r, p => if r = t ∧ p = 0 then start else 0
  | n+1, r, p => ∑ s : Ray, prepend z r s
      (lineSuffix z t n s (-(if r.2 then 1 else -1) + p))

def lineRooted (z : Var → R) (n : ℕ) (j : Fin 3) : R :=
  2 * lineSuffix z (j, true) n root 0 0

theorem mat_lineSuffix {z : Var → R} {i u v : R} (hi : i^2 = -1) (hd : u*v = z .d)
    (t : Ray) (n : ℕ) (r : Ray) (p : ℤ) :
    mat i u v (lineSuffix z t n r p) = Matrix.of (fun l m : Fin 2 =>
      line (blocks z i u v) n (r,l) (t,m) p) := by
  induction n generalizing r p with
  | zero =>
    rw [lineSuffix]
    split
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      ext l m
      fin_cases l <;> fin_cases m <;> simp [mat,start,line]
    · rename_i h
      rw [map_zero]
      ext l m
      simp only [Matrix.of_apply, line, Prod.mk.injEq, Matrix.zero_apply]
      rw [ite_eq_right (by tauto)]
  | succ n ih =>
    rw [lineSuffix, map_sum]
    ext l m
    simp only [Matrix.sum_apply, mat_prepend hi hd, ih, Matrix.of_apply, line,
      Matrix.mul_apply, Fintype.sum_prod_type]

theorem lineRooted_eq {z : Var → R} {i u v : R} (hi : i^2 = -1) (hd : u*v = z .d)
    (n : ℕ) (j : Fin 3) :
    lineRooted z n j =
      ∑ l : Fin 2, line (blocks z i u v) n ((0,true),l) ((j,true),l) 0 := by
  rw [lineRooted, ← trace_mat i u v, mat_lineSuffix hi hd]
  rfl

end Turns.CycleRow
