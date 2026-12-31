import Mathlib.Algebra.Ring.Defs

/-!
# Spinor recurrence for general proper cubic turns

Coordinates are in the basis 1, iσ₁, iσ₂, iσ₃. For u ⟂ v and
Q_u = iσ·u, the reduced turn is
m(1 + Q_{u×v}) + d(1 − Q_{u×v}) − n(Q_u + Q_v).
Coordinates centered at 20 fit into six-bit address fields.
-/

namespace Turns.SpinCompute

structure Spinor (R : Type) where
  w : R
  x : R
  y : R
  z : R

structure Weights (R : Type) where
  start : R
  a : R → R
  m : R → R
  n : R → R
  d : R → R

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
def turn (t : Weights R) (p m r s : Q) (u v w f g : Q → Q) : Q :=
  let a := plus (plus p m) (plus r s)
  let b := plus p (neg m)
  let c := plus r (neg s)
  let cross := plus (f b) (g c)
  let dir := plus (u a) (plus (v b) (w c))
  plus (plus (act t.m (plus a cross)) (act t.d (plus a (neg cross)))) (act t.n (neg dir))
def negX (p : Q) := neg (X p)
def negY (p : Q) := neg (Y p)
def negZ (p : Q) := neg (Z p)

def join (t : Weights R) (u : Nat) (px mx py my pz mz : Q) : Q :=
  match u with
  | 0 => plus (act t.a px) (turn t py my pz mz X Y Z Z negY)
  | 1 => plus (act t.a mx) (turn t py my pz mz negX Y Z negZ Y)
  | 2 => plus (act t.a py) (turn t pz mz px mx Y Z X X negZ)
  | 3 => plus (act t.a my) (turn t pz mz px mx negY Z X negX Z)
  | 4 => plus (act t.a pz) (turn t px mx py my Z X Y Y negX)
  | _ => plus (act t.a mz) (turn t px mx py my negZ X Y negY X)

def dist (x : Nat) := (x-20)+(20-x)
def width := 64
def unit := 64*64
def loc (x y z : Nat) := x + width*y + unit*z
def origin := loc 20 20 20
def suffix (t : Weights R) : Nat → Nat → Nat → Q
| 0, d, u =>
   if d == origin then join t u (initial t) zero zero zero zero zero else zero
| n+1, d, u =>
   match d+1 with
   | 0 => zero
   | d+1 =>
   if dist (d%64) + dist (d/64%64) + dist (d/4096) > n+1 then zero else
   join t u (suffix t n (d+1) 0) (suffix t n (d-1) 1)
      (suffix t n (d+64) 2) (suffix t n (d-64) 3)
      (suffix t n (d+4096) 4) (suffix t n (d-4096) 5)

def walk (t : Weights R) (n : Nat) := (suffix t (n-1) (origin+1) 0).w
end

variable {R : Type} [CommRing R]

def numeric (a m n d : R) : Weights R := ⟨1, (a * ·), (m * ·), (n * ·), (d * ·)⟩

end Turns.SpinCompute
