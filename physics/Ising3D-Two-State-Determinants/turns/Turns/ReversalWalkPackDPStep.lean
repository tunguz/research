import Turns.ReversalWalkTransfer
import Turns.ReversalWalkBits
import Mathlib.Tactic.Ring

/-!
# Packed transitions for the common-turn recurrence at three

In the quotient group algebra each variable acts by a cyclic shift.
The trace and determinant of the reversing block are minus the third
variable and minus its square. The transition formulas below collect
common terms before reducing the eight channels.
-/

namespace Turns.Reversal.Packed
open ReversalMixed.Walks

noncomputable def point (m : ℕ) (w : Fin 8 → ℕ) (j : Fin 8) : Ring m :=
  AddMonoidAlgebra.single (w j : ZMod m) 1

namespace Step
private def minus (a b : Pair) := fastAdd a (neg b)
local infixl:65 " ⊕₃ " => fastAdd
local infixl:65 " ⊖₃ " => minus

def blank : Vec Pair := ⟨(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩
def start : Vec Pair := ⟨(1,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩

def sum (a b : Vec Pair) : Vec Pair :=
  ⟨a.t ⊕₃ b.t, a.x ⊕₃ b.x, a.y ⊕₃ b.y, a.z ⊕₃ b.z,
   a.u ⊕₃ b.u, a.v ⊕₃ b.v, a.w ⊕₃ b.w, a.q ⊕₃ b.q⟩

variable (m : ℕ) (w : Fin 8 → ℕ)

def forward (v : Vec Pair) : Vec Pair :=
  let a := shift m (w 0)
  let b := shift m (w 1)
  let r := shift m (w 2)
  let d := shift m (w 3)
  let g := shift m (w 5)
  let h := shift m (w 6)
  let y := a v.y ⊕₃ d v.z
  let t := g v.y ⊖₃ b y ⊖₃ d v.x
  let x := v.t ⊕₃ a v.x ⊕₃ b v.y ⊕₃ g v.z
  let U := a v.u ⊖₃ g v.w ⊕₃ b (a v.w ⊕₃ d v.q) ⊕₃ d v.v
  let V := neg (v.u ⊕₃ b v.w ⊕₃ g v.q)
  let W := neg (d v.q)
  let Q := a v.q ⊕₃ v.w
  ⟨t ⊕₃ r U ⊕₃ h v.u, x ⊕₃ r V ⊕₃ h v.v, y ⊕₃ r W ⊕₃ h v.w,
   r Q ⊖₃ v.y ⊕₃ h v.q, U,V,W,Q⟩

def corner (v : Vec Pair) : Vec Pair :=
  let b := shift m (w 1)
  let r := shift m (w 2)
  let e := shift m (w 4)
  let i := shift m (w 7)
  let U := b v.u ⊕₃ e v.w
  let V := b v.v ⊕₃ e v.q
  ⟨r U ⊖₃ e v.y ⊕₃ i v.u, r V ⊖₃ e v.z ⊕₃ i v.v,
   v.t ⊕₃ b v.y ⊖₃ r v.u ⊕₃ i v.w, v.x ⊕₃ b v.z ⊖₃ r v.v ⊕₃ i v.q,
   U,V,neg v.u,neg v.v⟩

def reverse (v : Vec Pair) : Vec Pair :=
  let r := shift m (w 2)
  ⟨r (r v.u), r (r v.v), r (r v.w), r (r v.q),
   v.t ⊖₃ r v.u, v.x ⊖₃ r v.v, v.y ⊖₃ r v.w, v.z ⊖₃ r v.q⟩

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
  neg v.t ⊕₃ shift m (w 0) v.x ⊕₃ shift m (w 1) v.y ⊕₃ shift m (w 5) v.z
    ⊖₃ shift m (w 2) v.u ⊕₃ shift m (w 6) v.v ⊕₃ shift m (w 7) v.w

variable [NeZero m]

noncomputable def read (v : Vec Pair) : Vec (Ring m) :=
  ⟨decode m v.t, decode m v.x, decode m v.y, decode m v.z,
   decode m v.u, decode m v.v, decode m v.w, decode m v.q⟩

theorem read_blank : read m blank = zero := by simp [read,blank,zero]
theorem read_start : read m start = one := by simp [read,start,one]
theorem read_sum (a b : Vec Pair) : read m (sum a b) = plus (read m a) (read m b) := by
  simp only [read,sum,plus,decode_fastAdd]

omit [NeZero m] in
private theorem two : (2 : Ring m) = -1 := by
  simpa only [map_ofNat, map_neg, map_one] using
    congrArg (algebraMap (ZMod 3) (Ring m)) (show (2 : ZMod 3) = -1 by decide)

omit [NeZero m] in
private theorem two_mul' (a : Ring m) : a + a = -a := by rw [← two_mul, two, neg_one_mul]

set_option maxHeartbeats 2000000

theorem read_forward (v : Vec Pair) :
    read m (forward m w v) = straight (inputsX (point m w)) (read m v) := by
  simp only [forward,read,straight,inputsX,point,decode_shift,minus,decode_fastAdd,
    decode_neg,two,Vec.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ring

theorem read_corner (v : Vec Pair) :
    read m (corner m w v) = turn (inputsX (point m w)) (read m v) := by
  simp only [corner,read,turn,inputsX,point,decode_shift,minus,decode_fastAdd,
    decode_neg,two,Vec.mk.injEq]
  repeat' apply And.intro
  all_goals first | exact True.intro | ring

theorem read_reverse (v : Vec Pair) :
    read m (reverse m w v) = back (inputsX (point m w)) (read m v) := by
  simp only [reverse,read,back,inputsX,point,decode_shift,minus,decode_fastAdd,decode_neg,
    two,Vec.mk.injEq]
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
  simp only [finish,read,close,inputsX,point,decode_shift,minus,decode_fastAdd,
    decode_neg,two,two_mul']
  ring

end Step
end Turns.Reversal.Packed
