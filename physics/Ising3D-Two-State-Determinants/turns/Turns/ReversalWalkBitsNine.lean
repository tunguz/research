import Turns.ReversalWalkBits

/-!
# Two balanced ternary digits with a carry

Each plane pair represents the signed digit in −1, 0, 1. Adding two like
nonzero digits produces the opposite low digit and a carry with the input
sign. Multiplying this rule by three discards any carry from the high digit.
-/

namespace Turns.Reversal.Packed.Nine
abbrev Pair := Packed.Pair × Packed.Pair
abbrev Ring (m : ℕ) := AddMonoidAlgebra (ZMod 9) (ZMod m)

def digit (x : Packed.Pair) (i : ℕ) : ZMod 9 :=
  (if x.1.testBit i then 1 else 0) - (if x.2.testBit i then 1 else 0)

def bit (x : Pair) (i : ℕ) : ZMod 9 := digit x.1 i + 3 * digit x.2 i

noncomputable def decode (m : ℕ) [NeZero m] (x : Pair) : Ring m :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun i : ZMod m => bit x i.val)

def neg (x : Pair) : Pair := (Packed.neg x.1, Packed.neg x.2)

def carry (x y : Packed.Pair) : Packed.Pair :=
  let a := x.1 ^^^ x.2
  let b := y.1 ^^^ y.2
  ((x.1 &&& a) &&& (y.1 &&& b), (x.2 &&& a) &&& (y.2 &&& b))

def add (x y : Pair) : Pair :=
  (Packed.add x.1 y.1, Packed.add (Packed.add x.2 y.2) (carry x.1 y.1))

def sub (x y : Pair) : Pair := add x (neg y)

def shift (m k : ℕ) (x : Pair) : Pair := (Packed.shift m k x.1, Packed.shift m k x.2)

theorem digit_neg (x : Packed.Pair) (i : ℕ) : digit (Packed.neg x) i = -digit x i := by
  unfold digit Packed.neg
  rw [neg_sub]

theorem bit_neg (x : Pair) (i : ℕ) : bit (neg x) i = -bit x i := by
  simp only [bit, neg, digit_neg, mul_neg, neg_add]

theorem digit_carry (x y : Packed.Pair) (i : ℕ) :
    digit (Packed.add x y) i + 3 * digit (carry x y) i = digit x i + digit y i := by
  simp only [digit, carry, Packed.add, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases x.1.testBit i <;> cases x.2.testBit i <;>
    cases y.1.testBit i <;> cases y.2.testBit i <;> decide

theorem digit_high (x y : Packed.Pair) (i : ℕ) :
    3 * digit (Packed.add x y) i = 3 * digit x i + 3 * digit y i := by
  have h := congrArg ((3 : ZMod 9) * ·) (digit_carry x y i)
  simp only [mul_add, ← mul_assoc, show (3 : ZMod 9) * 3 = 0 by decide, zero_mul, add_zero] at h
  exact h

theorem bit_add (x y : Pair) (i : ℕ) : bit (add x y) i = bit x i + bit y i := by
  simp only [bit, add, digit_high]
  rw [add_comm (3 * _ + 3 * _) _, ← add_assoc, digit_carry, add_add_add_comm]

theorem bit_shift (m k : ℕ) [NeZero m] (x : Pair) (i : ZMod m) :
    bit (shift m k x) ((k : ZMod m) + i).val = bit x i.val := by
  simp only [bit, digit, shift, Packed.shift, rotate_bit]

theorem decode_coeff (m : ℕ) [NeZero m] (x : Pair) (i : ZMod m) :
    (decode m x).coeff i = bit x i.val := rfl

@[simp] theorem decode_zero (m : ℕ) [NeZero m] : decode m ((0, 0), (0, 0)) = 0 := by
  ext i
  simp [decode_coeff, bit, digit]

@[simp] theorem decode_one (m : ℕ) [NeZero m] : decode m ((1, 0), (0, 0)) = 1 := by
  ext i
  rw [decode_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : (1 : ℕ).testBit i.val = decide (i.val = 0) := by
    simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := i.val))
  simp [bit, digit, h, ZMod.val_eq_zero]
  simp [eq_comm]

@[simp] theorem decode_neg (m : ℕ) [NeZero m] (x : Pair) : decode m (neg x) = -decode m x := by
  ext i
  simp [decode_coeff, bit_neg]

@[simp] theorem decode_add (m : ℕ) [NeZero m] (x y : Pair) :
    decode m (add x y) = decode m x + decode m y := by
  ext i
  simp [decode_coeff, bit_add]

@[simp] theorem decode_sub (m : ℕ) [NeZero m] (x y : Pair) :
    decode m (sub x y) = decode m x - decode m y := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem decode_shift (m k : ℕ) [NeZero m] (x : Pair) :
    decode m (shift m k x) = AddMonoidAlgebra.single (k : ZMod m) 1 * decode m x := by
  ext j
  obtain ⟨i, rfl⟩ := (Equiv.addLeft (k : ZMod m)).surjective j
  change (decode m (shift m k x)).coeff (k + i : ZMod m) =
    (AddMonoidAlgebra.single (k : ZMod m) 1 * decode m x).coeff (k + i : ZMod m)
  rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul, decode_coeff, decode_coeff, bit_shift]

end Turns.Reversal.Packed.Nine
