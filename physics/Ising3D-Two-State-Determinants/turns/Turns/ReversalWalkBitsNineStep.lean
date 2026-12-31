import Turns.ReversalWalkTransfer
import Turns.ReversalWalkBitsNine
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Transitions for the common-turn recurrence modulo nine

In the quotient group algebra each variable acts by a cyclic shift.
The trace and determinant of the reversing block are twice the third
variable and twice its square. The transition formulas are collected
as in the modulo-three variant, retaining these factors of two.
-/

namespace Turns.Reversal.Packed.Nine
open ReversalMixed.Walks

noncomputable def point (m : ℕ) (w : Fin 8 → ℕ) (j : Fin 8) : Ring m :=
  AddMonoidAlgebra.single (w j : ZMod m) 1

/-- Doubling the low digit flips its sign and carries the original digit. -/
def twice (x : Pair) : Pair := (Packed.neg x.1, Packed.sub x.1 x.2)

theorem bit_twice (x : Pair) (i : ℕ) : bit (twice x) i = bit x i + bit x i := by
  simp only [bit, twice, Packed.sub, digit_high, digit_neg]
  have h : (9 : ZMod 9) * digit x.2 i = 0 := by
    rw [show (9 : ZMod 9) = 0 by decide, zero_mul]
  linear_combination -h

@[simp] theorem decode_twice (m : ℕ) [NeZero m] (x : Pair) :
    decode m (twice x) = decode m x + decode m x := by
  ext i
  simp [decode_coeff, bit_twice]

namespace Step
local infixl:65 " ⊕₉ " => add
local infixl:65 " ⊖₉ " => sub

def blank : Vec Pair := ⟨((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0))⟩
def start : Vec Pair := ⟨((1,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0)),((0,0),(0,0))⟩

def sum (a b : Vec Pair) : Vec Pair :=
  ⟨a.t ⊕₉ b.t, a.x ⊕₉ b.x, a.y ⊕₉ b.y, a.z ⊕₉ b.z,
   a.u ⊕₉ b.u, a.v ⊕₉ b.v, a.w ⊕₉ b.w, a.q ⊕₉ b.q⟩

variable (m : ℕ) (w : Fin 8 → ℕ)

def forward (v : Vec Pair) : Vec Pair :=
  let a := shift m (w 0)
  let b := shift m (w 1)
  let r := fun x => neg (twice (shift m (w 2) x))
  let d := shift m (w 3)
  let g := shift m (w 5)
  let h := shift m (w 6)
  let y := a v.y ⊕₉ d v.z
  let t := g v.y ⊖₉ b y ⊖₉ d v.x
  let x := v.t ⊕₉ a v.x ⊕₉ b v.y ⊕₉ g v.z
  let U := a v.u ⊖₉ g v.w ⊕₉ b (a v.w ⊕₉ d v.q) ⊕₉ d v.v
  let V := neg (v.u ⊕₉ b v.w ⊕₉ g v.q)
  let W := neg (d v.q)
  let Q := a v.q ⊕₉ v.w
  ⟨t ⊕₉ r U ⊕₉ h v.u, x ⊕₉ r V ⊕₉ h v.v, y ⊕₉ r W ⊕₉ h v.w,
   r Q ⊖₉ v.y ⊕₉ h v.q, U,V,W,Q⟩

def corner (v : Vec Pair) : Vec Pair :=
  let b := shift m (w 1)
  let r := fun x => neg (twice (shift m (w 2) x))
  let e := shift m (w 4)
  let i := shift m (w 7)
  let U := b v.u ⊕₉ e v.w
  let V := b v.v ⊕₉ e v.q
  ⟨r U ⊖₉ e v.y ⊕₉ i v.u, r V ⊖₉ e v.z ⊕₉ i v.v,
   v.t ⊕₉ b v.y ⊖₉ r v.u ⊕₉ i v.w, v.x ⊕₉ b v.z ⊖₉ r v.v ⊕₉ i v.q,
   U,V,neg v.u,neg v.v⟩

def reverse (v : Vec Pair) : Vec Pair :=
  let r := fun x => neg (twice (shift m (w 2) x))
  ⟨r (shift m (w 2) v.u), r (shift m (w 2) v.v), r (shift m (w 2) v.w), r (shift m (w 2) v.q),
   v.t ⊖₉ r v.u, v.x ⊖₉ r v.v, v.y ⊖₉ r v.w, v.z ⊖₉ r v.q⟩

def combine (a b c d e f : Vec Pair) : Vec Pair :=
  sum (sum (forward m w a) (reverse m w b)) (corner m w (sum (sum c d) (sum e f)))

def move (u : ℕ) (a b c d e f : Vec Pair) : Vec Pair :=
  match u with
  | 0 => combine m w a b c d e f
  | 1 => combine m w b a c d e f
  | 2 => combine m w c d a b e f
  | 3 => combine m w d c a b e f
  | 4 => combine m w e f a b c d
  | _ => combine m w f e a b c d

def finish (v : Vec Pair) : Pair :=
  twice v.t ⊕₉ shift m (w 0) v.x ⊕₉ shift m (w 1) v.y ⊕₉ shift m (w 5) v.z
    ⊕₉ twice (shift m (w 2) v.u) ⊕₉ shift m (w 6) v.v ⊕₉ shift m (w 7) v.w

variable [NeZero m]

noncomputable def read (v : Vec Pair) : Vec (Ring m) :=
  ⟨decode m v.t, decode m v.x, decode m v.y, decode m v.z,
   decode m v.u, decode m v.v, decode m v.w, decode m v.q⟩

theorem read_blank : read m blank = zero := by simp [read,blank,zero]
theorem read_start : read m start = one := by simp [read,start,one]
theorem read_sum (a b : Vec Pair) : read m (sum a b) = plus (read m a) (read m b) := by
  simp only [read,sum,plus,decode_add]

set_option maxHeartbeats 2000000

theorem read_forward (v : Vec Pair) :
    read m (forward m w v) = straight (inputsX (point m w)) (read m v) := by
  simp only [forward,read,straight,inputsX,point,decode_shift,decode_add,decode_sub,
    decode_neg,decode_twice,Vec.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ring

theorem read_corner (v : Vec Pair) :
    read m (corner m w v) = turn (inputsX (point m w)) (read m v) := by
  simp only [corner,read,turn,inputsX,point,decode_shift,decode_add,decode_sub,
    decode_neg,decode_twice,Vec.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ring

theorem read_reverse (v : Vec Pair) :
    read m (reverse m w v) = back (inputsX (point m w)) (read m v) := by
  simp only [reverse,read,back,inputsX,point,decode_shift,decode_sub,
    decode_neg,decode_twice,Vec.mk.injEq]
  repeat' apply And.intro
  all_goals ring

theorem read_combine (a b c d e f : Vec Pair) :
    read m (combine m w a b c d e f) =
      ReversalMixed.Walks.join (inputsX (point m w))
        (read m a) (read m b) (read m c) (read m d) (read m e) (read m f) := by
  simp only [combine,ReversalMixed.Walks.join,read_sum,read_forward,read_reverse,read_corner]

theorem read_move (u : ℕ) (a b c d e f : Vec Pair) :
    read m (move m w u a b c d e f) =
      next (inputsX (point m w)) u
        (read m a) (read m b) (read m c) (read m d) (read m e) (read m f) := by
  match u with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [move, next, read_combine]

theorem read_finish (v : Vec Pair) :
    decode m (finish m w v) = close (inputsX (point m w)) (read m v) := by
  simp only [finish,read,close,inputsX,point,decode_shift,decode_add,
    decode_twice]
  ring

end Step
end Turns.Reversal.Packed.Nine
