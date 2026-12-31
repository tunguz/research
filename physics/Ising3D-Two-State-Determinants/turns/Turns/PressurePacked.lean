import Mathlib.Data.Nat.Bitwise

/-!
# Packed transfer entries

Each entry occupies `w` bits followed by a guard bit. The guard absorbs
overflow until the next addition masks it off. Bond end points permute
the entries by bit flips of their zero-based index.
-/

namespace Turns.Pressure.Packed

/-- Entry `i` of a table stored as adjacent binary blocks. -/
def lane (w i x : ℕ) : ℕ := (x >>> ((w + 1) * i)) % 2 ^ w

/-- Concatenate `2^n` copies of a bit pattern of width `p`. -/
def copies (p a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 =>
    let m := copies p a n
    m ||| (m <<< (p * 2 ^ n))

/-- Mask selecting entries with index bit `k` equal to zero. -/
def mask (w n k : ℕ) : ℕ :=
  copies ((w + 1) * 2 ^ (k + 1)) ((1 <<< ((w + 1) * 2 ^ k)) - 1) (n - (k + 1))

/-- Simultaneously exchange all pairs of entries differing in bit `k`. -/
def flip (w n k x : ℕ) : ℕ :=
  let m := mask w n k
  let d := (w + 1) * 2 ^ k
  ((x &&& m) <<< d) ||| ((x >>> d) &&& m)

/-- Entrywise `x + 2^b * y`, with the low `w` bits retained. -/
def addShift (w n b x y : ℕ) : ℕ :=
  (x &&& copies (w + 1) (2 ^ w - 1) n) +
    ((y &&& copies (w + 1) (2 ^ (w - b) - 1) n) <<< b)

/-- Weight a set bit `k` by `2^b`. -/
def weigh (w n b k x : ℕ) : ℕ :=
  let l := x &&& mask w n k
  addShift w n b l (x ^^^ l)

/-- In-layer bond update. -/
def bond (w n b i j x : ℕ) : ℕ :=
  addShift w n b x (flip w n j (flip w n i x))

end Turns.Pressure.Packed
