import Turns.ReversalMomentExactData

/-!
# Rooted recurrence for the last-pole residual matrices

The matrices used here are twice the residual representatives, to avoid
division by two. At fixed final column each suffix is a two-entry column.
The six rays are ordered +x, -x, +y, -y, +z, -z.
-/

namespace Turns.ReversalMoment.Exact

structure Col (R : Type*) where
  f : R
  g : R

variable {R : Type*} [CommRing R]

def step (x U V : R) (a c u v w z : Col R) : Col R :=
  ⟨2*(-(x*a.g + U*a.g) + c.f + V*(u.g+v.g+w.g+z.g)) + (c.g + x*(x*c.g)),
   2*(a.f + (a.g + x*a.g) - c.f - x*c.g)⟩

def join (x U V : R) (u : ℕ) (a b c d e f : Col R) : Col R :=
  match u with
  | 0 => step x U V a b c d e f
  | 1 => step x U V b a c d e f
  | 2 => step x U V c d a b e f
  | 3 => step x U V d c a b e f
  | 4 => step x U V e f a b c d
  | _ => step x U V f e a b c d

def dist (a : ℕ) := (a-17) + (17-a)
def origin : ℕ := 17 + 64*17 + 4096*17
def zero : Col R := ⟨0,0⟩

def suffix (x U V : R) (j : Bool) : ℕ → ℕ → ℕ → Col R
  | 0, d, u =>
    if d == origin then
      join x U V u (if j then ⟨0,1⟩ else ⟨1,0⟩) zero zero zero zero zero
    else zero
  | n+1, d, u =>
    match d+1 with
    | 0 => zero
    | d+1 =>
      if dist (d%64) + dist (d/64%64) + dist (d/4096) > n+1 then zero
      else join x U V u
        (suffix x U V j n (d+1) 0) (suffix x U V j n (d-1) 1)
        (suffix x U V j n (d+64) 2) (suffix x U V j n (d-64) 3)
        (suffix x U V j n (d+4096) 4) (suffix x U V j n (d-4096) 5)

def run (x U V : R) (n : ℕ) :=
  (suffix x U V false (n-1) (origin+1) 0).f +
  (suffix x U V true (n-1) (origin+1) 0).g

def radix : ℤ := 2^72

def idx (t : Sparse.Term) : ℕ := 2*t.1 .a + t.1 .x + 18*t.1 .y + 162*t.1 .z
def pack (p : Sparse.Poly) : ℤ := (p.map fun t => t.2 * radix ^ idx t).sum

end Turns.ReversalMoment.Exact
