import Mathlib.Algebra.Ring.Defs

/-!
# Reciprocal spinor walk recurrence

A suffix starts just after a ray in the order +x, −x, +y, −y, +z, −z.
It includes the closing transition to +x. Its value has coordinates in
the basis (1, iσ₁, iσ₂, iσ₃). The operators X,Y,Z are left multiplication
by the last three basis elements. For each ray, join takes the straight
continuation with weight a, discards the reverse, and adds the four
perpendicular continuations with weights b + c iσ·(u×v).

We work through degree twelve. The three coordinates, centered at 13,
stay strictly between 0 and 32 and can share one natural number.
-/

namespace Turns.Reciprocal

structure Spinor (R : Type) where
  w : R
  x : R
  y : R
  z : R

structure Weights (R : Type) where
  start : R
  a : R → R
  b : R → R
  c : R → R

section
variable {R : Type} [Add R] [Neg R] [Zero R]
local notation "Q" => Spinor R

def plus (p q : Q) : Q := ⟨p.w+q.w,p.x+q.x,p.y+q.y,p.z+q.z⟩
def neg (p : Q) : Q := ⟨-p.w, -p.x, -p.y, -p.z⟩
def act (f : R → R) (p : Q) : Q := ⟨f p.w, f p.x, f p.y, f p.z⟩
def X (p : Q) : Q := ⟨-p.x,p.w,p.z,-p.y⟩
def Y (p : Q) : Q := ⟨-p.y,-p.z,p.w,p.x⟩
def Z (p : Q) : Q := ⟨-p.z,p.y,-p.x,p.w⟩
def initial (s : Weights R) : Q := ⟨s.start,0,0,0⟩
def zero : Q := ⟨0,0,0,0⟩
def turn (t : Weights R) (p m r s : Q) (f g : Q → Q) : Q :=
  plus (act t.b (plus (plus p m) (plus r s))) (act t.c (plus (f (plus p (neg m))) (g (plus r (neg s)))))
def negX (p : Q) := neg (X p)
def negY (p : Q) := neg (Y p)
def negZ (p : Q) := neg (Z p)

def join (t : Weights R) (u : Nat) (px mx py my pz mz : Q) : Q :=
  match u with
  | 0 => plus (act t.a px) (turn t py my pz mz Z negY)
  | 1 => plus (act t.a mx) (turn t py my pz mz negZ Y)
  | 2 => plus (act t.a py) (turn t pz mz px mx X negZ)
  | 3 => plus (act t.a my) (turn t pz mz px mx negX Z)
  | 4 => plus (act t.a pz) (turn t px mx py my Y negX)
  | _ => plus (act t.a mz) (turn t px mx py my negY X)

def dist (x : Nat) := (x-13)+(13-x)
def width := 32
def unit := 32*32
def loc (x y z : Nat) := x + width*y + unit*z
def origin := loc 13 13 13
def suffix (t : Weights R) : Nat → Nat → Nat → Q
| 0, d, u =>
   if d == origin then join t u (initial t) zero zero zero zero zero else zero
| n+1, d, u =>
   match d+1 with
   | 0 => zero
   | d+1 =>
   if dist (d%32) + dist (d/32%32) + dist (d/1024) > n+1 then zero else
   join t u (suffix t n (d+1) 0) (suffix t n (d-1) 1)
      (suffix t n (d+32) 2) (suffix t n (d-32) 3)
      (suffix t n (d+1024) 4) (suffix t n (d-1024) 5)

def walk (t : Weights R) (n : Nat) := (suffix t (n-1) (origin+1) 0).w
end

variable {R : Type} [CommRing R]

def numeric (a b c : R) : Weights R := ⟨1, (a * ·), (b * ·), (c * ·)⟩

end Turns.Reciprocal
