import Turns.ReversalWalkTransferNine

/-!
# Computing the projection of the divided row

Multiplication by three in the residue ring of order nine suppresses
the low digit. The high balanced digit is then exactly the quotient
modulo three. This argument is applied independently to each bucket.
-/
namespace Turns.Reversal.Packed.Nine
open MvPolynomial Poles

def stepSix (m : ℕ) (w : Weights) (v : Pair) : Pair :=
  sub (sub (shift m (3*w 7) v) (shift m (6*w 1) v)) (shift m (3*w 4) v)

def cubeSix (m : ℕ) (w : Weights) : Pair :=
  let f := stepSix m w
  f (f (f ((1,0),(0,0))))

def dividedBits (m : ℕ) (w : Weights) (trace18 : Pair) : Packed.Pair :=
  (sub trace18 (cubeSix m w)).2

variable (m : ℕ) [NeZero m] (w : Weights)

theorem decode_stepSix (v : Pair) :
    decode m (stepSix m w v) = project m w liftSix * decode m v := by
  simp [stepSix,project,liftSix,variableAt,AddMonoidAlgebra.single_pow,nsmul_eq_mul,sub_mul]

theorem decode_cubeSix :
    decode m (cubeSix m w) = project m w liftSix ^ 3 := by
  simp only [cubeSix, decode_stepSix, decode_one, mul_one]
  ring

private theorem digit_exact : ∀ (a b c d : Bool) (z : ZMod 9),
    (if a then 1 else 0 : ZMod 9) - (if b then 1 else 0) +
      3 * ((if c then 1 else 0) - (if d then 1 else 0)) = 3 * z →
    (if c then 1 else 0 : ZMod 3) - (if d then 1 else 0) = down z := by
  decide +kernel

theorem decode_high (x : Pair) (z : Ring m) (h : decode m x = 3 * z) :
    Packed.decode m x.2 = AddMonoidAlgebra.mapRingHom _ down z := by
  ext i
  have he := congrArg (fun a : Ring m => a.coeff i) h
  change (decode m x).coeff i = (3 * z).coeff i at he
  rw [decode_coeff, show 3 * z = z + z + z by ring] at he
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  rw [Packed.decode_coeff,AddMonoidAlgebra.coeff_mapRingHom]
  apply digit_exact (x.1.1.testBit i.val) (x.1.2.testBit i.val)
      (x.2.1.testBit i.val) (x.2.2.testBit i.val)
  exact he.trans (by ring)

theorem project_divided (trace18 : Pair) (h : decode m trace18 = project m w (reduced 18)) :
    Packed.project m w (map (Int.castRingHom (ZMod 3)) dividedRow) =
      Packed.decode m (dividedBits m w trace18) := by
  rw [← down_project, dividedBits]
  symm
  apply decode_high
  rw [decode_sub, h, decode_cubeSix, divided_eq]

end Turns.Reversal.Packed.Nine

