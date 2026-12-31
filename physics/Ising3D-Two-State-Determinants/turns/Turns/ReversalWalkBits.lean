import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Signed ternary bit planes in a cyclic group algebra

Both set and both unset encode zero. There is no well-formedness
hypothesis on the two naturals. The low `m` bits are the coefficients
indexed by `ZMod m`. Rotation clips the high bits before wrapping, so
even a noncanonical input has the advertised meaning.

Only the interpretation uses the noncomputable group algebra. The actual
operations reduce to Boolean operations and shifts on natural numbers.
-/

namespace Turns.Reversal.Packed

abbrev Pair := ℕ × ℕ
abbrev Ring (m : ℕ) := AddMonoidAlgebra (ZMod 3) (ZMod m)

def bit (x : Pair) (i : ℕ) : ZMod 3 :=
  (if x.1.testBit i then 1 else 0) - (if x.2.testBit i then 1 else 0)

noncomputable def decode (m : ℕ) [NeZero m] (x : Pair) : Ring m :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm fun i : ZMod m => bit x i.val)

def neg (x : Pair) : Pair := (x.2, x.1)

/-- Normalise overlaps. For opposite signs the two bits cancel. For two
equal nonzero signs the sum in characteristic three has the other sign. -/
def add (x y : Pair) : Pair :=
  let a := x.1 ^^^ x.2
  let b := y.1 ^^^ y.2
  let p := x.1 &&& a
  let q := x.2 &&& a
  let r := y.1 &&& b
  let s := y.2 &&& b
  let d := a ^^^ b
  (((p ||| r) &&& d) ||| (q &&& s), ((q ||| s) &&& d) ||| (p &&& r))

def sub (x y : Pair) : Pair := add x (neg y)

def rotate (m k x : ℕ) : ℕ :=
  let a := k % m
  let mask := (1 <<< m) - 1
  ((x <<< a) &&& mask) ||| ((x &&& mask) >>> (m - a))

def shift (m k : ℕ) (x : Pair) : Pair := (rotate m k x.1, rotate m k x.2)

theorem bit_neg (x : Pair) (i : ℕ) : bit (neg x) i = -bit x i := by
  unfold bit neg
  rw [neg_sub]

theorem bit_add (x y : Pair) (i : ℕ) : bit (add x y) i = bit x i + bit y i := by
  simp only [bit, add, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases x.1.testBit i <;> cases x.2.testBit i <;>
    cases y.1.testBit i <;> cases y.2.testBit i <;> decide

theorem add_disjoint (x y : Pair) : (add x y).1 &&& (add x y).2 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [add, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases x.1.testBit i <;> cases x.2.testBit i <;>
    cases y.1.testBit i <;> cases y.2.testBit i <;> rfl

theorem rotate_bit (m k x : ℕ) [NeZero m] (i : ZMod m) :
    (rotate m k x).testBit ((k : ZMod m) + i).val = x.testBit i.val := by
  have h := ZMod.val_lt i
  have h' := ZMod.val_lt (k : ZMod m)
  have h'' := ZMod.val_lt ((k : ZMod m) + i)
  simp only [rotate, Nat.one_shiftLeft, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true h'', Bool.and_true, ← ZMod.val_natCast m k]
  by_cases t : (k : ZMod m).val + i.val < m
  · rw [ZMod.val_add_of_lt t]
    rw [decide_eq_true (by omega : (k : ZMod m).val + i.val ≥ (k : ZMod m).val),
      decide_eq_false (by omega :
        ¬m - (k : ZMod m).val + ((k : ZMod m).val + i.val) < m)]
    simp
  · rw [ZMod.val_add_of_le (Nat.le_of_not_lt t)]
    rw [decide_eq_false (by omega : ¬(k : ZMod m).val + i.val - m ≥ (k : ZMod m).val),
      show m - (k : ZMod m).val + ((k : ZMod m).val + i.val - m) = i.val by omega]
    simp [h]

theorem bit_shift (m k : ℕ) [NeZero m] (x : Pair) (i : ZMod m) :
    bit (shift m k x) ((k : ZMod m) + i).val = bit x i.val := by
  simp only [bit, shift, rotate_bit]

theorem decode_coeff (m : ℕ) [NeZero m] (x : Pair) (i : ZMod m) :
    (decode m x).coeff i = bit x i.val := rfl

@[simp] theorem decode_zero (m : ℕ) [NeZero m] : decode m (0, 0) = 0 := by
  ext i
  simp [decode_coeff, bit]

@[simp] theorem decode_one (m : ℕ) [NeZero m] : decode m (1, 0) = 1 := by
  ext i
  rw [decode_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have h : (1 : ℕ).testBit i.val = decide (i.val = 0) := by
    simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := i.val))
  simp [bit, h, ZMod.val_eq_zero]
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

/-- Same representation as `add`, with fewer bitwise operations per transition. -/
def fastAdd (x y : Pair) : Pair :=
  let a := x.1 ||| y.1
  let b := x.2 ||| y.2
  let c := x.1 &&& y.1
  let d := x.2 &&& y.2
  let u := a ^^^ d
  let v := b ^^^ c
  ((a ^^^ v) &&& u, (b ^^^ u) &&& v)

theorem fastAdd_eq (x y : Pair) : fastAdd x y = add x y := by
  refine Prod.ext ?_ ?_
  all_goals
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [fastAdd, add, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases x.1.testBit i <;> cases x.2.testBit i <;>
      cases y.1.testBit i <;> cases y.2.testBit i <;> rfl

@[simp] theorem decode_fastAdd (m : ℕ) [NeZero m] (x y : Pair) :
    decode m (fastAdd x y) = decode m x + decode m y := by
  rw [fastAdd_eq,decode_add]

end Turns.Reversal.Packed
