import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.NormNum

/-!
# The scalar endpoint of the cyclic proof

The final case of `research/directional_turns/cyclic.md` has a scalar
nonbacktracking walk, with two complex weights for straight transitions
and turns. We check the four rooted traces, eliminate the scale and
multiplier, and give an integral Bézout identity for the remaining pair
of polynomials. The earlier reduction to this scalar case is separate.
-/

namespace Turns.Scalar

section Polynomials

variable {R : Type*} [CommRing R]

/-- The rooted return polynomials use the straight-to-turn ratio as variable. -/
def p4 (_ : R) : R := 4

def p6 (z : R) : R := 12 * z^2 + 32

def p8 (z : R) : R := 24 * z^4 + 176 * z^2 + 384 * z + 180

def p10 (z : R) : R :=
  40 * z^6 + 560 * z^4 + 1920 * z^3 + 4320 * z^2 + 4320 * z + 3600

def quartic (z : R) : R := 399 * z^4 + 676 * z^2 - 11616 * z + 2555

def sextic (z : R) : R :=
  142 * z^6 + 773 * z^4 - 2904 * z^3 - 2214 * z^2 - 6534 * z - 1605

theorem quartic_identity (z : R) :
    44^2 * p8 z - 500 * (p6 z)^2 = -64 * quartic z := by
  unfold p6 p8 quartic
  ring

theorem sextic_identity (z : R) :
    44^3 * p10 z - 6600 * (p6 z)^3 = -56320 * sextic z := by
  unfold p6 p10 sextic
  ring

def bezoutA (z : R) : R :=
  -6962895653924491882 * z^5 - 3106997847728685910 * z^4 -
  40724139026184558633 * z^3 + 110515470976953492369 * z^2 +
  115661022466519201389 * z + 308180150231768828709

def bezoutB (z : R) : R :=
  19564756097999100429 * z^3 + 8730226346786941395 * z^2 +
  41072482181318949121 * z - 512737686959180757281

/-- Clearing the denominators in the extended Euclidean algorithm over ℚ. -/
theorem bezout (z : R) :
    bezoutA z * quartic z + bezoutB z * sextic z = 1610344271411654472787500 := by
  unfold bezoutA bezoutB quartic sextic
  ring

theorem no_common_root [CharZero R] (z : R)
    (h₄ : quartic z = 0) (h₆ : sextic z = 0) : False := by
  have h := bezout z
  rw [h₄, h₆] at h
  norm_num at h

end Polynomials

section Elimination

variable {K : Type*} [Field K] [CharZero K]

open Polynomial in
theorem coprime : IsCoprime (quartic (X : K[X])) (sextic X) := by
  let a : K := 1610344271411654472787500
  have ha : a ≠ 0 := by norm_num [a]
  refine ⟨C a⁻¹ * bezoutA X, C a⁻¹ * bezoutB X, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout, ← C_ofNat, ← map_mul,
    inv_mul_cancel₀ ha, map_one]

/-- Eliminate the square of the turn weight using the sixth-order row. -/
theorem no_normalized_match (z y : K)
    (h₆ : y^2 * p6 z = 44) (h₈ : y^4 * p8 z = 500)
    (h₁₀ : y^6 * p10 z = 6600) : False := by
  have hq : -64 * quartic z = 0 := by
    rw [← quartic_identity, ← h₆, ← h₈]
    ring
  have hs : -56320 * sextic z = 0 := by
    rw [← sextic_identity, ← h₆, ← h₁₀]
    ring
  exact no_common_root z ((mul_eq_zero.mp hq).resolve_left (by norm_num))
    ((mul_eq_zero.mp hs).resolve_left (by norm_num))

/-- The logarithmic derivative requires `-6 * μ * Tₙ = n * fₙ`.
The fourth row forces the common factor `-6 * μ * y^4` to be three. -/
theorem no_polynomial_match (μ y z : K)
    (h₄ : -6 * μ * (y^4 * p4 z) = 12)
    (h₆ : -6 * μ * (y^6 * p6 z) = 132)
    (h₈ : -6 * μ * (y^8 * p8 z) = 1500)
    (h₁₀ : -6 * μ * (y^10 * p10 z) = 19800) : False := by
  have hc : -6 * μ * y^4 = 3 := by
    apply mul_right_cancel₀ (show (4 : K) ≠ 0 by norm_num)
    rw [mul_assoc, show y^4 * 4 = y^4 * p4 z from rfl, h₄]
    norm_num
  apply no_normalized_match z y
  · apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
    calc
      _ = (-6 * μ * y^4) * (y^2 * p6 z) := by rw [hc]
      _ = -6 * μ * (y^6 * p6 z) := by ring
      _ = 3 * 44 := by rw [h₆]; norm_num
  · apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
    calc
      _ = (-6 * μ * y^4) * (y^4 * p8 z) := by rw [hc]
      _ = -6 * μ * (y^8 * p8 z) := by ring
      _ = 3 * 500 := by rw [h₈]; norm_num
  · apply mul_left_cancel₀ (show (3 : K) ≠ 0 by norm_num)
    calc
      _ = (-6 * μ * y^4) * (y^6 * p10 z) := by rw [hc]
      _ = -6 * μ * (y^10 * p10 z) := by ring
      _ = 3 * 6600 := by rw [h₁₀]; norm_num

end Elimination

/-! ## Nonbacktracking returns

The list recursion records each history with multiplicity. We keep
the six directional step counts and the number of straight transitions,
and group the histories by their last ray.
-/

inductive Ray
  | xp | xm | yp | ym | zp | zm

structure State where
  xp : ℕ
  xm : ℕ
  yp : ℕ
  ym : ℕ
  zp : ℕ
  zm : ℕ
  straight : ℕ

structure Slots (α : Type) where
  xp : α
  xm : α
  yp : α
  ym : α
  zp : α
  zm : α

def move (r : Ray) (s : State) : State :=
  match r with
  | .xp => {s with xp := s.xp + 1}
  | .xm => {s with xm := s.xm + 1}
  | .yp => {s with yp := s.yp + 1}
  | .ym => {s with ym := s.ym + 1}
  | .zp => {s with zp := s.zp + 1}
  | .zm => {s with zm := s.zm + 1}

def mark (s : State) : State := {s with straight := s.straight + 1}

def advance (r : Ray) (same turns : List State) : List State :=
  (same.map mark ++ turns).map (move r)

/-- For each new ray the old ray is either the same ray or on another axis. -/
def grow (w : Slots (List State)) : Slots (List State) :=
  let sx := w.xp ++ w.xm
  let sy := w.yp ++ w.ym
  let sz := w.zp ++ w.zm
  ⟨advance .xp w.xp (sy ++ sz), advance .xm w.xm (sy ++ sz),
   advance .yp w.yp (sx ++ sz), advance .ym w.ym (sx ++ sz),
   advance .zp w.zp (sx ++ sy), advance .zm w.zm (sx ++ sy)⟩

/-- The first step is fixed to +x. The argument is the number of further steps. -/
def histories : ℕ → Slots (List State)
  | 0 => ⟨[⟨1, 0, 0, 0, 0, 0, 0⟩], [], [], [], [], []⟩
  | k+1 => grow (histories k)

/-- Close the last transition into +x, excluding -x and marking +x. -/
def close (w : Slots (List State)) : List State :=
  w.xp.map mark ++ w.yp ++ w.ym ++ w.zp ++ w.zm

def returned (m : ℕ) (s : State) : Bool :=
  s.straight == m && s.xp == s.xm && s.yp == s.ym && s.zp == s.zm

/-- Counts indexed by the number of straight transitions, including the join. -/
def counts (n : ℕ) : List ℕ :=
  (List.range (n+1)).map fun m =>
    ((close (histories (n-1))).filter (returned m)).length

private def population (w : Slots (List State)) : ℕ :=
  w.xp.length + w.xm.length + w.yp.length + w.ym.length + w.zp.length + w.zm.length

private theorem population_histories (k : ℕ) : population (histories k) = 5^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [histories, pow_succ, ← ih]
    simp only [population, grow, advance, List.length_map, List.length_append]
    omega

private theorem close_length (k : ℕ) : (close (histories k)).length ≤ 5^k := by
  rw [← population_histories]
  simp only [close, population, List.length_map, List.length_append]
  omega

private def size (s : State) : ℕ := s.xp + s.xm + s.yp + s.ym + s.zp + s.zm

private def bounded (n k : ℕ) (ls : List State) : Prop :=
  ∀ s ∈ ls, size s = n ∧ s.straight ≤ k

private theorem bounded_append {n k : ℕ} {l r : List State} :
    bounded n k (l ++ r) ↔ bounded n k l ∧ bounded n k r := by
  simp [bounded, or_imp, forall_and, and_assoc, and_left_comm, and_comm]

private theorem bounded_mark {n k : ℕ} {l : List State} (hl : bounded n k l) :
    bounded n (k+1) (l.map mark) := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact ⟨(hl s hs).1, Nat.succ_le_succ (hl s hs).2⟩

private theorem bounded_weaken {n k : ℕ} {l : List State} (hl : bounded n k l) :
    bounded n (k+1) l :=
  fun s hs => ⟨(hl s hs).1, Nat.le_succ_of_le (hl s hs).2⟩

private theorem bounded_advance {n k : ℕ} {l t : List State} (r : Ray)
    (hl : bounded n k l) (ht : bounded n k t) :
    bounded (n+1) (k+1) (advance r l t) := by
  intro u hu
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hsize, hstraight⟩ := bounded_append.mpr ⟨bounded_mark hl, bounded_weaken ht⟩ s hs
  cases r <;> simp only [size, move] at * <;> omega

private def valid (k : ℕ) (w : Slots (List State)) : Prop :=
  bounded (k+1) k w.xp ∧ bounded (k+1) k w.xm ∧ bounded (k+1) k w.yp ∧
  bounded (k+1) k w.ym ∧ bounded (k+1) k w.zp ∧ bounded (k+1) k w.zm

private theorem valid_histories (k : ℕ) : valid k (histories k) := by
  induction k with
  | zero => simp [histories, valid, bounded, size]
  | succ k ih =>
    obtain ⟨a, b, c, d, e, f⟩ := ih
    have x := bounded_append.mpr ⟨a, b⟩
    have y := bounded_append.mpr ⟨c, d⟩
    have z := bounded_append.mpr ⟨e, f⟩
    exact ⟨bounded_advance .xp a (bounded_append.mpr ⟨y, z⟩),
      bounded_advance .xm b (bounded_append.mpr ⟨y, z⟩),
      bounded_advance .yp c (bounded_append.mpr ⟨x, z⟩),
      bounded_advance .ym d (bounded_append.mpr ⟨x, z⟩),
      bounded_advance .zp e (bounded_append.mpr ⟨x, y⟩),
      bounded_advance .zm f (bounded_append.mpr ⟨x, y⟩)⟩

private theorem bounded_close (k : ℕ) : bounded (k+1) (k+1) (close (histories k)) := by
  obtain ⟨a, _, c, d, e, f⟩ := valid_histories k
  simp only [close, bounded_append]
  exact ⟨⟨⟨⟨bounded_mark a, bounded_weaken c⟩, bounded_weaken d⟩,
    bounded_weaken e⟩, bounded_weaken f⟩

/-- Before closure a walk of length k+1 has k transitions. -/
theorem histories_bound (k : ℕ) :
    let w := histories k
    (∀ s ∈ w.xp, s.straight ≤ k) ∧ (∀ s ∈ w.xm, s.straight ≤ k) ∧
    (∀ s ∈ w.yp, s.straight ≤ k) ∧ (∀ s ∈ w.ym, s.straight ≤ k) ∧
    (∀ s ∈ w.zp, s.straight ≤ k) ∧ (∀ s ∈ w.zm, s.straight ≤ k) := by
  obtain ⟨a,b,c,d,e,f⟩ := valid_histories k
  exact ⟨fun s h => (a s h).2, fun s h => (b s h).2, fun s h => (c s h).2,
    fun s h => (d s h).2, fun s h => (e s h).2, fun s h => (f s h).2⟩

theorem close_bound (k : ℕ) : ∀ s ∈ close (histories k), s.straight ≤ k+1 :=
  fun s h => (bounded_close k s h).2

/-! ## A fast kernel computation

The code below packs counts into digits of a natural number. Each straight
transition contributes one unit to the digit index. A step along a ray of
signed offset `r` contributes `11 * (121 + r)` units. The offsets are ±1, ±11,
±121, so after `n` steps the digit index is
`m + 11 * (121 * n + x + 11 * y + 121 * z)`. Here `m` includes the final
straight transition, if present. For `n ≤ 10` it is at most 10. Each of the
three displacements has magnitude at most 10, so successive reduction
modulo 11 isolates the zero-displacement digits. Noncentral collisions
are harmless since even the *total* number of histories with the first
ray fixed is at most `5^9 < 2^21`, the digit base.
-/

private theorem sum_map_shift {α : Type} (xs : List α) (idx : α → ℕ) (d : ℕ) :
    (xs.map (fun x => 2 ^ (21 * (idx x + d)))).sum =
    (xs.map (fun x => 2 ^ (21 * idx x))).sum <<< (21 * d) := by
  rw [Nat.shiftLeft_eq]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    rw [Nat.mul_add, Nat.pow_add]

private theorem sum_map_advance {α : Type} (xs : List α) (idx : α → ℕ)
    (f : α → α) (d : ℕ) (h : ∀ x, x ∈ xs → idx (f x) = idx x + d) :
    ((xs.map f).map (fun x => 2 ^ (21 * idx x))).sum =
      (xs.map (fun x => 2 ^ (21 * idx x))).sum <<< (21 * d) := by
  rw [← sum_map_shift, List.map_map]
  apply congrArg List.sum
  apply List.map_eq_map_iff.mpr
  intro x hx
  simp [h x hx]

private def extend (r : ℕ) (same turns : ℕ) : ℕ :=
  ((same <<< 21) + turns) <<< (21 * 11 * r)

private def step (w : Slots ℕ) : Slots ℕ :=
  let sx := w.xp + w.xm
  let sy := w.yp + w.ym
  let sz := w.zp + w.zm
  ⟨extend 122 w.xp (sy + sz), extend 120 w.xm (sy + sz),
   extend 132 w.yp (sx + sz), extend 110 w.ym (sx + sz),
   extend 242 w.zp (sx + sy), extend 0 w.zm (sx + sy)⟩

private def walks : ℕ → Slots ℕ
  | 0 => ⟨1 <<< (21 * 11 * 122), 0, 0, 0, 0, 0⟩
  | k + 1 => step (walks k)

/-- Packed count rows for lengths 1 through 10. The digit base and the
displacement encoding are specific to this range. -/
def packedCounts (n : ℕ) : List ℕ :=
  let w := walks (n - 1)
  let closed := (w.xp <<< 21) + w.yp + w.ym + w.zp + w.zm
  let row := closed >>> (21 * 11 * 121 * n)
  (List.range (n+1)).map fun m => (row >>> (21 * m)) % (2^21)

private def index (s : State) : ℕ :=
  s.straight + 11 * (122*s.xp + 120*s.xm + 132*s.yp + 110*s.ym + 242*s.zp)

private def weight : Ray → ℕ
  | .xp => 122
  | .xm => 120
  | .yp => 132
  | .ym => 110
  | .zp => 242
  | .zm => 0

private def encode (l : List State) : ℕ :=
  (l.map (fun s => 2^(21 * index s))).sum

private def pack (w : Slots (List State)) : Slots ℕ :=
  ⟨encode w.xp, encode w.xm, encode w.yp, encode w.ym, encode w.zp, encode w.zm⟩

private theorem encode_append (l r : List State) :
    encode (l ++ r) = encode l + encode r := by
  simp only [encode, List.map_append, List.sum_append]

private theorem encode_mark (l : List State) : encode (l.map mark) = encode l <<< 21 := by
  exact sum_map_advance l index mark 1 (by intro s _; simp only [index, mark]; omega)

private theorem encode_advance (r : Ray) (l t : List State) :
    encode (advance r l t) = extend (weight r) (encode l) (encode t) := by
  have h := sum_map_advance (l.map mark ++ t) index (move r) (11 * weight r)
    (by intro s _; cases r <;> simp only [index, move, weight] <;> omega)
  change encode (advance r l t) = encode (l.map mark ++ t) <<< (21 * (11 * weight r)) at h
  rw [h, encode_append, encode_mark, ← Nat.mul_assoc]
  rfl

private theorem pack_histories (k : ℕ) : pack (histories k) = walks k := by
  induction k with
  | zero =>
    simp only [pack, histories, encode, walks, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.shiftLeft_eq, Nat.one_mul]
    rw [show index ⟨1, 0, 0, 0, 0, 0, 0⟩ = 11 * 122 by decide, ← Nat.mul_assoc]
  | succ k ih =>
    rw [histories, walks, ← ih]
    simp only [pack, grow, step, encode_advance, encode_append, weight]

/-- For lengths ≤ 10 the extracted digit can only count returns of the specified weight. -/
theorem return_digit_iff (n m j : ℕ) (x y z : ℤ)
    (hn : n ≤ 10) (hm : m ≤ n) (hj : j ≤ n)
    (hx : - (n : ℤ) ≤ x ∧ x ≤ n) (hy : - (n : ℤ) ≤ y ∧ y ≤ n)
    (hz : - (n : ℤ) ≤ z ∧ z ≤ n) :
    (m : ℤ) + 11 * (121 * n + x + 11 * y + 121 * z) = j + 11 * (121 * (n : ℤ)) ↔
      m = j ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  omega

/-- The entire population of tails (five choices per step) fits in one digit. -/
theorem tail_count_lt_base (n : ℕ) (hn : n ≤ 10) : 5^(n - 1) < (2 : ℕ)^21 := by
  have h : 5^(n - 1) ≤ (5 : ℕ)^9 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_le_of_lt h (by decide)

private def tails (xs : List ℕ) : List ℕ :=
  (xs.filter (· != 0)).map Nat.pred

private theorem split_digit (b : ℕ) (xs : List ℕ) :
    (xs.map (fun i => b^i)).sum =
    (xs.filter (· == 0)).length + b * ((tails xs).map (fun i => b^i)).sum := by
  induction xs with
  | nil => simp [tails]
  | cons x xs ih =>
    cases x with
    | zero =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.pow_zero]
      simp [tails, Nat.add_comm, Nat.add_left_comm]
    | succ x =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.pow_succ]
      simp [tails, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.mul_comm]

private theorem tails_count (xs : List ℕ) (k : ℕ) :
    ((tails xs).filter (· == k)).length = (xs.filter (· == k+1)).length := by
  unfold tails
  rw [List.filter_map, List.length_map, List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  cases x <;> simp

private theorem digit_sum_base (b : ℕ) (ls : List ℕ) (k : ℕ) (h : ls.length < b) :
    ((ls.map (fun i => b^i)).sum / b^k) % b = (ls.filter (· == k)).length := by
  induction k generalizing ls with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, split_digit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (List.length_filter_le _ _) h)
  | succ k ih =>
    have ht : (tails ls).length < b := by
      rw [tails, List.length_map]
      exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) h
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    rw [Nat.pow_succ, Nat.mul_comm (b^k), ← Nat.div_div_eq_div_mul,
      split_digit, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (List.length_filter_le _ _) h),
      Nat.zero_add, ih (tails ls) ht, tails_count]

/-- Extraction of a base-2^21 digit counts occurrences, as long as the
entire population is smaller than the base. -/
theorem digit_sum (ls : List ℕ) (k : ℕ) (h : ls.length < 2^21) :
    ((ls.map (fun i => 2^(21*i))).sum >>> (21 * k)) % 2^21 = (ls.filter (· == k)).length := by
  rw [Nat.shiftRight_eq_div_pow]
  simp only [Nat.pow_mul]
  exact digit_sum_base (2^21) ls k h

private theorem return_iff (s : State) (n j : ℕ) (hn : n ≤ 10) (hj : j ≤ n)
    (hs : size s = n ∧ s.straight ≤ n) :
    (index s == 11 * 121 * n + j) = returned j s := by
  obtain ⟨hs, hm⟩ := hs
  unfold size at hs
  have h := return_digit_iff n s.straight j
    (s.xp - (s.xm : ℤ)) (s.yp - (s.ym : ℤ)) (s.zp - (s.zm : ℤ))
    hn hm hj (by omega) (by omega) (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [index, returned, Bool.and_eq_true, beq_iff_eq]
  omega

private theorem encode_close (k : ℕ) :
    encode (close (histories k)) = ((walks k).xp <<< 21) +
      (walks k).yp + (walks k).ym + (walks k).zp + (walks k).zm := by
  rw [← pack_histories]
  simp only [close, pack, encode_append, encode_mark]

/-- For all lengths used in this proof the packed computation is exactly
the enumeration of histories by last ray and directional step counts. -/
theorem counts_eq_packed (n : ℕ) (hn : 1 ≤ n) (ht : n ≤ 10) :
    counts n = packedCounts n := by
  unfold counts packedCounts
  dsimp only
  apply List.map_eq_map_iff.mpr
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hj)
  let l := close (histories (n-1))
  have hlen : (l.map index).length < 2^21 := by
    rw [List.length_map]
    exact lt_of_le_of_lt (close_length _) (tail_count_lt_base n ht)
  have hs : bounded n n l := by
    have h := bounded_close (n-1)
    rw [Nat.sub_add_cancel hn] at h
    exact h
  rw [← encode_close, ← Nat.shiftRight_add, show 21 * 11 * 121 * n + 21 * j =
    21 * (11 * 121 * n + j) by ring]
  have hd := digit_sum (l.map index) (11 * 121 * n + j) hlen
  rw [List.map_map, List.filter_map, List.length_map] at hd
  refine Eq.trans ?_ hd.symm
  apply congrArg List.length
  apply List.filter_congr
  intro s h
  exact (return_iff s n j ht hj' (hs s h)).symm

theorem counts_four : counts 4 = [4, 0, 0, 0, 0] := by
  rw [counts_eq_packed _ (by decide) (by decide)]
  decide +kernel

theorem counts_six : counts 6 = [32, 0, 12, 0, 0, 0, 0] := by
  rw [counts_eq_packed _ (by decide) (by decide)]
  decide +kernel

theorem counts_eight : counts 8 = [180, 384, 176, 0, 24, 0, 0, 0, 0] := by
  rw [counts_eq_packed _ (by decide) (by decide)]
  decide +kernel

theorem counts_ten : counts 10 = [3600, 4320, 4320, 1920, 560, 0, 40, 0, 0, 0, 0] := by
  rw [counts_eq_packed _ (by decide) (by decide)]
  decide +kernel

/-! ## Scalar trace equations -/

section Rooted

variable {R : Type*} [CommRing R]

/-- Homogeneous evaluation of a count row in ascending order. Its m-th
entry multiplies `b^m * y^(n-m)` for a row of length n+1. -/
def weighted (b y : R) : List ℕ → R
  | [] => 0
  | a :: l => a * y^l.length + b * weighted b y l

/-- Rooted trace with straight weight b, turn weight y and no reversals. -/
def rooted (b y : R) (n : ℕ) : R := weighted b y (counts n)

theorem rooted_four (b y : R) : rooted b y 4 = y^4 * p4 b := by
  rw [rooted, counts_four]
  norm_num [weighted, p4]
  ring

theorem rooted_six (z y : R) : rooted (z*y) y 6 = y^6 * p6 z := by
  rw [rooted, counts_six]
  norm_num [weighted, p6]
  ring

theorem rooted_eight (z y : R) : rooted (z*y) y 8 = y^8 * p8 z := by
  rw [rooted, counts_eight]
  norm_num [weighted, p8]
  ring

theorem rooted_ten (z y : R) : rooted (z*y) y 10 = y^10 * p10 z := by
  rw [rooted, counts_ten]
  norm_num [weighted, p10]
  ring

end Rooted

/-- No complex scalar nonbacktracking model with an arbitrary multiplier
satisfies all four pressure equations, even allowing zero weights. -/
theorem no_match (μ b y : ℂ)
    (h₄ : -6 * μ * rooted b y 4 = 12)
    (h₆ : -6 * μ * rooted b y 6 = 132)
    (h₈ : -6 * μ * rooted b y 8 = 1500)
    (h₁₀ : -6 * μ * rooted b y 10 = 19800) : False := by
  rw [rooted_four] at h₄
  have hy : y ≠ 0 := by
    intro hy
    rw [hy] at h₄
    norm_num at h₄
  have hb := div_mul_cancel₀ b hy
  have h₆' := rooted_six (b/y) y
  have h₈' := rooted_eight (b/y) y
  have h₁₀' := rooted_ten (b/y) y
  rw [hb] at h₆' h₈' h₁₀'
  rw [h₆'] at h₆
  rw [h₈'] at h₈
  rw [h₁₀'] at h₁₀
  exact no_polynomial_match μ y (b/y) h₄ h₆ h₈ h₁₀

end Turns.Scalar
