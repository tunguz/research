import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases

/-! # Scalar rays for the binary interpolation witness

A path starts in state `i`. A transition from `u` to `v` moves along `u`,
so a closed path contributes to the diagonal of `(DS)^n` exactly when its
last state is again `i`. Each path contributes one copy of its displacement.
-/

namespace Turns.Seed

abbrev Ray := Fin 6
abbrev Site := ℤ × ℤ × ℤ

def sBits : ℕ := 15323437
def qBits : ℕ := 11832185

/-- Index of a perpendicular pair in lexicographic order. -/
def turnIndex (u v : Ray) : ℕ := 4 * u.val + (if v < u then v.val else v.val - 2)

/-- Straight transitions have weight one and reversals weight zero. -/
def allowed (bits : ℕ) (u v : Ray) : Bool :=
  if u.val / 2 = v.val / 2 then u == v else bits.testBit (turnIndex u v)

def incoming (bits : ℕ) (v : Ray) : List Ray :=
  [0, 1, 2, 3, 4, 5].filter fun u => allowed bits u v

def move (u : Ray) (p : Site) : Site :=
  match u with
  | 0 => (p.1 + 1, p.2.1, p.2.2)
  | 1 => (p.1 - 1, p.2.1, p.2.2)
  | 2 => (p.1, p.2.1 + 1, p.2.2)
  | 3 => (p.1, p.2.1 - 1, p.2.2)
  | 4 => (p.1, p.2.1, p.2.2 + 1)
  | 5 => (p.1, p.2.1, p.2.2 - 1)

def paths (bits : ℕ) (i : Ray) : ℕ → Ray → List Site
  | 0, v => if i = v then [(0,0,0)] else []
  | n+1, v => (incoming bits v).flatMap fun u => (paths bits i n u).map (move u)

def trace (bits n : ℕ) : ℕ :=
  let diag := fun i => (paths bits i n i).count (0,0,0)
  diag 0 + diag 1 + diag 2 + diag 3 + diag 4 + diag 5

end Turns.Seed
