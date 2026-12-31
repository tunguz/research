import Mathlib.Algebra.Ring.Defs

/-!
# Integer recurrence for the two mixed branches

The stored vectors represent the eight products
1, A, B, AB, C, AC, BC, ABC in reversed order within each word.
The transition formulas implement the polarized Cayley-Hamilton relations.
Scaling the three matrices by two avoids halves throughout the calculation.
-/
namespace Turns.ReversalMixed.Walks

structure Inputs (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  g : R
  h : R
  i : R

variable {R : Type*} [CommRing R]

def params (j : Bool) (K r l : R) : Inputs R :=
  let k := 1 + K
  let B := if j then 3*k-1 else 2-3*k
  let q := K*((if j then 1 else -2) + k*r)
  let p := K*(1-k*r)
  ⟨2*(1+r), r*B, 2*(r-1), 4*r*(1+p), 2*r^2*k*K, 2*(r-1)^2,
    2*r*(q+r*B), 2*(r^2-1)-4*r*p, 2*r*(l+r*B)⟩

structure Vec (R : Type*) where
  t : R
  x : R
  y : R
  z : R
  u : R
  v : R
  w : R
  q : R

def plus (a b : Vec R) : Vec R :=
  ⟨a.t+b.t,a.x+b.x,a.y+b.y,a.z+b.z,a.u+b.u,a.v+b.v,a.w+b.w,a.q+b.q⟩

def zero : Vec R := ⟨0,0,0,0,0,0,0,0⟩
def one : Vec R := ⟨1,0,0,0,0,0,0,0⟩

def straight (p : Inputs R) (r : Vec R) : Vec R :=
  let G := p.g - p.a*p.b
  let H := p.h - p.a*p.c
  let bd := p.b*p.d
  let t := G*r.y - p.d*r.x - bd*r.z
  let x := r.t + p.a*r.x + p.b*r.y + p.g*r.z
  let y := p.a*r.y+p.d*r.z
  let t' := G*r.w - p.d*r.v - bd*r.q
  let x' := r.u + p.a*r.v + p.b*r.w + p.g*r.q
  let y' := p.a*r.w+p.d*r.q
  ⟨t+p.c*t'+H*r.u,x+p.c*x'+H*r.v,y+p.c*y'+H*r.w,-r.y-p.c*r.w+H*r.q,
   p.a*r.u-t',p.a*r.v-x',p.a*r.w-y',p.a*r.q+r.w⟩

def turn (p : Inputs R) (r : Vec R) : Vec R :=
  let I := p.i - p.b*p.c
  let y := r.u+p.b*r.w
  let z := r.v+p.b*r.q
  ⟨-p.e*r.y-p.c*(p.e*r.w)+I*r.u,-p.e*r.z-p.c*(p.e*r.q)+I*r.v,
   r.t+p.b*r.y+p.c*y+I*r.w,r.x+p.b*r.z+p.c*z+I*r.q,
   p.b*r.u+p.e*r.w,p.b*r.v+p.e*r.q,p.b*r.w-y,p.b*r.q-z⟩

def back (p : Inputs R) (r : Vec R) : Vec R :=
  ⟨-p.f*r.u,-p.f*r.v,-p.f*r.w,-p.f*r.q,
    r.t+p.c*r.u,r.x+p.c*r.v,r.y+p.c*r.w,r.z+p.c*r.q⟩

def join (p : Inputs R) (a b c d e f : Vec R) : Vec R :=
  plus (plus (straight p a) (back p b)) (turn p (plus (plus c d) (plus e f)))

def next (p : Inputs R) (u : ℕ) (a b c d e f : Vec R) : Vec R :=
  match u with
  | 0 => join p a b c d e f
  | 1 => join p b a c d e f
  | 2 => join p c d a b e f
  | 3 => join p d c a b e f
  | 4 => join p e f a b c d
  | _ => join p f e a b c d

def dist (x : ℕ) := (x-15)+(15-x)
def origin := 15+32*15+1024*15

def suffix (p : Inputs R) : ℕ → ℕ → ℕ → Vec R
  | 0, d, u =>
    if d == origin then next p u one zero zero zero zero zero else zero
  | n+1, d, u =>
    match d+1 with
    | 0 => zero
    | d+1 =>
    if dist (d%32) + dist (d/32%32) + dist (d/1024) > n+1 then zero else
    next p u (suffix p n (d+1) 0) (suffix p n (d-1) 1)
      (suffix p n (d+32) 2) (suffix p n (d-32) 3)
      (suffix p n (d+1024) 4) (suffix p n (d-1024) 5)

def root (p : Inputs R) (n : ℕ) := suffix p (2*n-1) (origin+1) 0

def close (p : Inputs R) (v : Vec R) :=
  v.t+v.t + p.a*v.x + p.b*v.y + p.g*v.z + p.c*v.u + p.h*v.v + p.i*v.w

def row (j : Bool) (n : ℕ) (K r l : R) : R :=
  let p := params j K r l
  close p (root p n)

end Turns.ReversalMixed.Walks
