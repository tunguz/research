import Turns.BinaryData

/-!
# Binary walk recurrence for the two interpolation witnesses

Ray indices 0 through 5 stand for +x, −x, +y, −y, +z, −z. State `2*u+a`
has ray `u` and internal channel `a`. A block is a nibble with bit `2*a+d`
giving entry `(a,d)`. The 24 perpendicular pairs are in lexicographic order.

At length `k`, displacement `(x,y,z)` is recorded at bit `c*k + x + b*y + c*z`.
A shift accounts for the ray at the source of a transition. XOR adds over
the binary field. The two lemmas below show why the origin can be read
without interference at the required even lengths. Other sites can collide.
-/

namespace Turns.Binary.Packed

/-- Triangular seed with diagonal bit masks S and Q and upper mask R. -/
def block74 (j : Nat) : Nat :=
  ((15323437 >>> j) % 2) + 2 * ((2752199 >>> j) % 2) + 8 * ((11832185 >>> j) % 2)

/-- The digits of `63cea7c46926aa7437725417` in order of increasing turn
index. Reversing their display puts turn zero in the least significant nibble. -/
def block148 (j : Nat) : Nat :=
  (0x7145277347aa62964c7aec36 >>> (4 * j)) % 16

/-- Straight blocks are identity, reversals zero. -/
def edge (block : Nat → Nat) (r s : Nat) : Bool :=
  let u := r / 2
  let v := s / 2
  if u / 2 = v / 2 then r == s
  else (block (4 * u + (if v < u then v else v - 2))).testBit (2 * (r % 2) + s % 2)

def shift (b c u : Nat) : Nat :=
  let s := if u / 2 = 0 then 1 else if u / 2 = 1 then b else c
  if u % 2 = 0 then c + s else c - s

/-- Right multiplication by the transfer matrix, with displacement shifts. -/
def step (b c : Nat) (block x : Nat → Nat) (s : Nat) : Nat :=
  (List.range 12).foldl (fun r i =>
    if edge block i s then r ^^^ (x i <<< shift b c (i / 2)) else r) 0

def walks (b c : Nat) (block : Nat → Nat) (start : Nat) : Nat → Nat → Nat
  | 0 => fun s => if s = start then 1 else 0
  | k + 1 => step b c block (walks b c block start k)

/-- Destination ray of perpendicular pair `j`; its source is `j / 4`. -/
def dest (j : Nat) : Nat :=
  if j % 4 < 2 * (j / 8) then j % 4 else j % 4 + 2

/-- Read the length-`k-1` paths ending in state `2*u+a` at the displacement
cancelled by ray `u`. The starting state specifies the other end of the turn. -/
def derivative (b c : Nat) (block : Nat → Nat) (start k u a : Nat) : Bool :=
  (walks b c block start (k - 1) (2 * u + a)).testBit (c * k - shift b c u)

private theorem packed_bound {x y z : Int} {n : Nat} (h : x.natAbs + y.natAbs + z.natAbs ≤ n) :
    -(n : Int) ≤ x + y - z ∧ x + y - z ≤ (n : Int) := by
  have h' := Nat.le_trans (Int.natAbs_sub_le (x+y) z)
    (Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le x y) z.natAbs) h)
  clear h
  omega

/-- At even length at most 74, the seed encoding isolates the origin. -/
theorem packed_origin {x y z : Int} (h : x.natAbs + y.natAbs + z.natAbs ≤ 74)
    (heven : (x + y + z) % 2 = 0) :
    x + 38*y + 1444*z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro hzero
    have h₁ := packed_bound h
    have h₂ := packed_bound (x := -x) (y := y) (z := z) (n := 74) (by simpa using h)
    have h₃ := packed_bound (x := x) (y := y) (z := -z) (n := 74) (by simpa using h)
    have h₄ := packed_bound (x := -x) (y := y) (z := -z) (n := 74) (by simpa using h)
    clear h
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz with rfl | rfl | rfl <;> omega
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem small_pair148 {n k : Int}
    (bound : -148 ≤ n ∧ n ≤ 148) (even : n % 2 = 0) (h : n + 75*k = 0) : k = 0 := by
  omega

/-- The larger calculation uses the decomposition
`x + 2776*y + 2849*z = (x + y - z) + 75*(37*y + 38*z)`.
The even first summand has magnitude below 150, so a zero encoding forces
both summands to vanish. The same bound on `-x + y - z` then forces `y + z = 0`. -/
theorem packed_origin148 {x y z : Int} (h : x.natAbs + y.natAbs + z.natAbs ≤ 148)
    (heven : (x + y + z) % 2 = 0) :
    x + 2776*y + 2849*z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 := by
  constructor
  · intro hzero
    have hbound := packed_bound h
    have hsmall := packed_bound (x := -x) (y := y) (z := z) (n := 148) (by simpa using h)
    clear h
    have heq : 37*y + 38*z = 0 := small_pair148 hbound (by omega) (by omega)
    clear heven hbound
    have hsum : 150*(y + z) = -x + y - z := by omega
    have hboth : y + z = 0 := by clear heq hzero; omega
    clear hsmall hsum
    have hy : y = 0 := by clear hzero; omega
    have hz : z = 0 := by omega
    exact ⟨by omega, hy, hz⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

end Turns.Binary.Packed
