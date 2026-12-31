import Turns.ReversalRepeatFinTransTree
import Turns.ReversalRepeatFinTransDiagBase

/-! # A direct homogeneous extraction from the ternary walk archive -/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

def move (g d e b i c : ℕ) (v : ℕ × ℕ × ℕ) : Term :=
  term g (d+v.2.1) e b v.1 i (c*v.2.2)

def part (w s a b r d e g h i c : ℕ) : Chain :=
  let k := b+d+2*e+g+i
  if k ≤ w then
    (Diag.terms a r h (w-k)).map (move g d e b i (c*s^i))
  else []

def image (w s : ℕ) (xs : List ℕ) : List Chain :=
  xs.map (Finite.decode (part w s))

def output (g d e b m _h z _t c : ℕ) : Term := term g d e b m z (2*c)
def legal (_g _d _e _b _m h _z t _c : ℕ) : Bool := h+t == 0

def writes (q : ℤ) (n : ℕ) (xs : List ℕ) : List Chain :=
  let w := n / Residue.rootExponent n / 2
  let s := (-(q : ZMod 3)).val
  let c := (-Residue.target q n).val
  [term 0 0 0 0 0 w c] :: (xs.map (Finite.decode output)) :: image w s (Conv.archive n)

def compare (q : ℤ) (n : ℕ) (xs : List ℕ) : Bool :=
  xs.all (Finite.decode legal) && clear (collect (writes q n xs))

def agreement (q : ℤ) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | n::ns, x::xs => compare q n x && agreement q ns xs
  | _, _ => false

end Turns.Reversal.Poles.Secondary.Trans
