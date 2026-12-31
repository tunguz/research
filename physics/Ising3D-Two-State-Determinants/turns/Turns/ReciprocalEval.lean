import Turns.ReciprocalWalk
import Turns.ReciprocalDigit
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Verification of the integer encoding for spinor walk polynomials

For a walk with n transitions let i = (number of scalar turns) + 13 *
(number of cross-product turns). Through n = 12 this determines both numbers
and the remaining degree of the straight weight a. The coefficient model
stores the integer coefficients as a function of i. The packed model instead
evaluates at a = 1, b = 2^42, c = (2^42)^13.

The invariant Valid simultaneously bounds all signed coefficients, proves
the support bound on the degree and verifies evaluation in a commutative
ring. Each step adds one straight and eight turn terms, so 9^n suffices
even for intermediate spinor components. This justifies recovering each
signed coefficient, including zeros, from the single integer evaluation.
-/

namespace Turns.Reciprocal

/-- Advance the turn exponent code by r positions. -/
def shift (r : ℕ) (f : ℕ → ℤ) (i : ℕ) := if r ≤ i then f (i-r) else 0
def coeff : Weights (ℕ → ℤ) := ⟨fun i => if i = 0 then 1 else 0, shift 0, shift 1, shift 13⟩

variable {R : Type} [CommRing R]

def degree (i : ℕ) := i % 13 + i / 13

structure Model (R : Type) [CommRing R] where
  a : R
  b : R
  c : R
  w : ℕ → ℕ → R
  start : w 0 0 = 1
  stepA : ∀ n i, n < 12 → degree i ≤ n → w (n+1) (i+0) = a * w n i
  stepB : ∀ n i, n < 12 → degree i ≤ n → w (n+1) (i+1) = b * w n i
  stepC : ∀ n i, n < 12 → degree i ≤ n → w (n+1) (i+13) = c * w n i

def Model.t (M : Model R) := numeric M.a M.b M.c

open Finset

variable {M : Model R} {n : ℕ} {C D : ℤ} {f g : ℕ → ℤ} {p q : R}
structure Valid (M : Model R) (n : ℕ) (C : ℤ) (f : ℕ → ℤ) (p : R) : Prop where
  bound : ∀ i, |f i| ≤ C
  supp : ∀ i, n < degree i → f i = 0
  eval : p = ∑ i ∈ range (13*n+1), (f i : R) * M.w n i

theorem Valid.zero (M : Model R) (n : ℕ) (h : 0 ≤ C) : Valid M n C 0 0 := by
  constructor <;> simp [h]

theorem Valid.initial (M : Model R) : Valid M 0 1 coeff.start M.t.start := by
  constructor
  · intro i
    simp [coeff]
    split <;> simp
  · intro i hi
    have : i ≠ 0 := by rintro rfl; simp [degree] at hi
    simp [coeff, this]
  · simp [coeff, Model.t, numeric, M.start]

theorem Valid.plus (h : Valid M n C f p) (k : Valid M n D g q) :
    Valid M n (C + D) (f + g) (p + q) where
  bound i := (abs_add_le _ _).trans (add_le_add (h.bound i) (k.bound i))
  supp i hi := by simp [h.supp i hi, k.supp i hi]
  eval := by simp [h.eval, k.eval, add_mul, sum_add_distrib]

theorem Valid.neg (h : Valid M n C f p) : Valid M n C (-f) (-p) where
  bound i := by simpa using h.bound i
  supp i hi := by simp [h.supp i hi]
  eval := by simp [h.eval, sum_neg_distrib]

theorem Valid.step (h : Valid M n C f p) (hn : n < 12) (r : ℕ)
    (hr : r = 0 ∨ r = 1 ∨ r = 13) (a : R)
    (ha : ∀ n i, n < 12 → degree i ≤ n → M.w (n+1) (i+r) = a * M.w n i) :
    Valid M (n+1) C (shift r f) (a * p) := by
  constructor
  · intro i
    unfold shift
    split
    · exact h.bound _
    · rw [abs_zero]
      exact le_trans (abs_nonneg _) (h.bound 0)
  · intro i hi
    unfold shift
    split
    · apply h.supp
      unfold degree at *
      omega
    · rfl
  · have he : 13*(n+1)+1 = r + (13*(n+1)+1-r) := by omega
    rw [he, sum_range_add]
    rw [sum_eq_zero (s := range r) (by
      intro i hi
      simp [shift, not_le.mpr (mem_range.mp hi)])]
    rw [zero_add, h.eval, mul_sum]
    calc
      _ = ∑ i ∈ range (13*n+1), ((shift r f (r+i) : ℤ) : R) * M.w (n+1) (r+i) := by
        apply sum_congr rfl
        intro i _
        simp only [shift, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left]
        by_cases hi : degree i ≤ n
        · rw [Nat.add_comm r i, ha _ _ hn hi]
          ring
        · simp [h.supp i (by omega)]
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        simp only [mem_range] at hi
        have hz := h.supp i (by unfold degree; omega)
        simp [shift, hz]

structure Correct (M : Model R) (n : ℕ) (C : ℤ) (f : Spinor (ℕ → ℤ)) (p : Spinor R) : Prop where
  w : Valid M n C f.w p.w
  x : Valid M n C f.x p.x
  y : Valid M n C f.y p.y
  z : Valid M n C f.z p.z

namespace Correct
variable {f g : Spinor (ℕ → ℤ)} {p q : Spinor R}

theorem add (h : Correct M n C f p) (k : Correct M n D g q) :
    Correct M n (C+D) (plus f g) (plus p q) :=
  ⟨h.w.plus k.w, h.x.plus k.x, h.y.plus k.y, h.z.plus k.z⟩

theorem opp (h : Correct M n C f p) : Correct M n C (neg f) (neg p) :=
  ⟨h.w.neg, h.x.neg, h.y.neg, h.z.neg⟩

theorem leftX (h : Correct M n C f p) : Correct M n C (X f) (X p) :=
  ⟨h.x.neg, h.w, h.z, h.y.neg⟩

theorem leftY (h : Correct M n C f p) : Correct M n C (Y f) (Y p) :=
  ⟨h.y.neg, h.z.neg, h.w, h.x⟩

theorem leftZ (h : Correct M n C f p) : Correct M n C (Z f) (Z p) :=
  ⟨h.z.neg, h.y, h.x.neg, h.w⟩

theorem straight (h : Correct M n C f p) (hn : n < 12) :
    Correct M (n+1) C (act coeff.a f) (act M.t.a p) :=
  ⟨h.w.step hn 0 (by decide) _ M.stepA,
   h.x.step hn 0 (by decide) _ M.stepA,
   h.y.step hn 0 (by decide) _ M.stepA,
   h.z.step hn 0 (by decide) _ M.stepA⟩

theorem scalar (h : Correct M n C f p) (hn : n < 12) :
    Correct M (n+1) C (act coeff.b f) (act M.t.b p) :=
  ⟨h.w.step hn 1 (by decide) _ M.stepB,
   h.x.step hn 1 (by decide) _ M.stepB,
   h.y.step hn 1 (by decide) _ M.stepB,
   h.z.step hn 1 (by decide) _ M.stepB⟩

theorem cross (h : Correct M n C f p) (hn : n < 12) :
    Correct M (n+1) C (act coeff.c f) (act M.t.c p) :=
  ⟨h.w.step hn 13 (by decide) _ M.stepC,
   h.x.step hn 13 (by decide) _ M.stepC,
   h.y.step hn 13 (by decide) _ M.stepC,
   h.z.step hn 13 (by decide) _ M.stepC⟩

theorem empty (M : Model R) (n : ℕ) (h : 0 ≤ C) : Correct M n C zero zero :=
  ⟨Valid.zero _ _ h, Valid.zero _ _ h, Valid.zero _ _ h, Valid.zero _ _ h⟩

theorem extend (hn : n < 12) (u : ℕ)
    {f₀ f₁ f₂ f₃ f₄ f₅ : Spinor (ℕ → ℤ)} {p₀ p₁ p₂ p₃ p₄ p₅ : Spinor R}
    (h₀ : Correct M n (9^n) f₀ p₀) (h₁ : Correct M n (9^n) f₁ p₁)
    (h₂ : Correct M n (9^n) f₂ p₂) (h₃ : Correct M n (9^n) f₃ p₃)
    (h₄ : Correct M n (9^n) f₄ p₄) (h₅ : Correct M n (9^n) f₅ p₅) :
    Correct M (n+1) (9^(n+1))
      (join coeff u f₀ f₁ f₂ f₃ f₄ f₅) (join M.t u p₀ p₁ p₂ p₃ p₄ p₅) := by
  let d : ℤ := 9^n
  rw [show (9 : ℤ)^(n+1) = d + (((d+d)+(d+d))+((d+d)+(d+d))) by unfold d; ring]
  match u with
  | 0 =>
    exact (h₀.straight hn).add ((((h₂.add h₃).add (h₄.add h₅)).scalar hn).add
      (((h₂.add h₃.opp).leftZ.add (h₄.add h₅.opp).leftY.opp).cross hn))
  | 1 =>
    exact (h₁.straight hn).add ((((h₂.add h₃).add (h₄.add h₅)).scalar hn).add
      (((h₂.add h₃.opp).leftZ.opp.add (h₄.add h₅.opp).leftY).cross hn))
  | 2 =>
    exact (h₂.straight hn).add ((((h₄.add h₅).add (h₀.add h₁)).scalar hn).add
      (((h₄.add h₅.opp).leftX.add (h₀.add h₁.opp).leftZ.opp).cross hn))
  | 3 =>
    exact (h₃.straight hn).add ((((h₄.add h₅).add (h₀.add h₁)).scalar hn).add
      (((h₄.add h₅.opp).leftX.opp.add (h₀.add h₁.opp).leftZ).cross hn))
  | 4 =>
    exact (h₄.straight hn).add ((((h₀.add h₁).add (h₂.add h₃)).scalar hn).add
      (((h₀.add h₁.opp).leftY.add (h₂.add h₃.opp).leftX.opp).cross hn))
  | _+5 =>
    exact (h₅.straight hn).add ((((h₀.add h₁).add (h₂.add h₃)).scalar hn).add
      (((h₀.add h₁.opp).leftY.opp.add (h₂.add h₃.opp).leftX).cross hn))

theorem suffix_correct (M : Model R) (k d u : ℕ) (hk : k < 12) :
    Correct M (k+1) (9^(k+1)) (suffix coeff k d u) (suffix M.t k d u) := by
  have nonneg (i : ℕ) : 0 ≤ (9 : ℤ)^i := pow_nonneg (by decide) _
  induction k generalizing d u with
  | zero =>
    rw [suffix, suffix]
    split
    · have E := empty M 0 (nonneg 0)
      have I : Correct M 0 (9^0) (initial coeff) (initial M.t) := by
        rw [pow_zero]
        exact ⟨Valid.initial M, Valid.zero _ _ (by decide), Valid.zero _ _ (by decide),
          Valid.zero _ _ (by decide)⟩
      exact extend (by decide) u I E E E E E
    · exact empty M _ (nonneg _)
  | succ k ih =>
    rw [suffix, suffix]
    split
    · exact empty M _ (nonneg _)
    · apply extend hk <;> exact ih _ _ (by omega)

end Correct

theorem walk_valid (M : Model R) (hn : 0 < n) (hn' : n ≤ 12) :
    Valid M n (9^n) (walk coeff n) (walk M.t n) := by
  cases n with
  | zero => omega
  | succ k => exact (Correct.suffix_correct M k (origin+1) 0 (by omega)).w

def packedModel : Model ℤ where
  a := 1
  b := radix
  c := radix^13
  w _ i := radix^i
  start := pow_zero _
  stepA := by intros; simp
  stepB := by intros; rw [pow_succ, mul_comm]
  stepC := by intros; rw [pow_add, mul_comm]

def monomial (a b c : R) (n i : ℕ) :=
  a^(n-degree i) * b^(i%13) * c^(i/13)

def polynomialModel (a b c : R) : Model R where
  a := a
  b := b
  c := c
  w := monomial a b c
  start := by simp [monomial]
  stepA := by
    intro n i hn hi
    unfold monomial
    rw [add_zero, show n+1-degree i = (n-degree i)+1 by omega, pow_succ]
    ring
  stepB := by
    intro n i hn hi
    unfold monomial degree at *
    rw [show (i+1)%13 = i%13+1 by omega, show (i+1)/13 = i/13 by omega,
      show n+1-(i%13+1+i/13) = n-(i%13+i/13) by omega, pow_succ]
    ring
  stepC := by
    intro n i hn hi
    unfold monomial degree at *
    rw [show (i+13)%13 = i%13 by omega, show (i+13)/13 = i/13+1 by omega,
      show n+1-(i%13+(i/13+1)) = n-(i%13+i/13) by omega, pow_succ]
    ring
def packed (n : ℕ) := walk (numeric (1 : ℤ) radix (radix^13)) n
def row (n : ℕ) := ((List.range (13*n+1)).map fun i => (i, digit (packed n) i)).filter
  fun p => p.2 != 0

theorem unpack (hn : 0 < n) (hn' : n ≤ 12) (k : ℕ) :
    digit (packed n) k = walk coeff n k := by
  have h := walk_valid packedModel hn hn'
  have eq : packed n = ∑ i ∈ range (13*n+1), walk coeff n i * radix^i := by
    simpa only [Int.cast_id, packed, Model.t, packedModel] using h.eval
  rw [eq]
  apply digit_sum
  · intro i
    exact le_trans (h.bound i) (pow_le_pow_right₀ (by decide) hn')
  · intro i hi
    apply h.supp
    unfold degree
    omega

def evalRow (a b c : R) (n : ℕ) (xs : List (ℕ × ℤ)) :=
  (xs.map fun p => (p.2 : R) * monomial a b c n p.1).sum

theorem evalRow_filter (a b c : R) (n : ℕ) (xs : List (ℕ × ℤ)) :
    evalRow a b c n (xs.filter fun p => p.2 != 0) = evalRow a b c n xs := by
  unfold evalRow
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [h, ih]

/-- Recover the entire closed-walk half-trace over any commutative ring. -/
theorem eval_walk (a b c : R) (hn : 0 < n) (hn' : n ≤ 12) :
    walk (numeric a b c) n = evalRow a b c n (row n) := by
  rw [row, evalRow_filter]
  have e := (walk_valid (polynomialModel a b c) hn hn').eval
  have h := List.sum_toFinset
    (fun i => (walk coeff n i : R) * monomial a b c n i) (List.nodup_range : (List.range (13*n+1)).Nodup)
  rw [show (List.range (13*n+1)).toFinset = range (13*n+1) by ext i; simp] at h
  exact e.trans (h.trans (by
    simp only [evalRow, List.map_map, Function.comp_def, unpack hn hn']))



set_option maxHeartbeats 15000000 in
theorem row2 : row 2 =
    [] := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem row4 : row 4 =
    [(4, 4), (28, -24), (52, 4)] := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem row6 : row 6 =
    [(4, 12), (6, 32), (28, -72), (30, -48), (42, -224), (52, 12),
     (54, -48), (78, 32)] := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem row8 : row 8 =
    [(4, 24), (6, 176), (7, 384), (8, 180), (28, -144), (30, -304),
     (31, -768), (32, -560), (42, -896), (43, -640), (52, 24), (54, -304),
     (55, -640), (56, 568), (67, -768), (78, 176), (80, -560), (91, 384),
     (104, 180)] := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem row10 : row 10 =
    [(4, 40), (6, 560), (7, 1920), (8, 4320), (9, 4320), (10, 3600),
     (28, -240), (30, -1040), (31, -3840), (32, -8320), (33, -8800), (34, -7200),
     (42, -2240), (43, -3200), (44, -4800), (45, -4640), (46, -5920), (52, 40),
     (54, -1040), (55, -3200), (56, 1600), (57, 2720), (58, 3920), (67, -3840),
     (68, -4800), (69, 2720), (70, 13760), (78, 560), (80, -8320), (81, -4640),
     (82, 3920), (91, 1920), (93, -8800), (94, -5920), (104, 4320), (106, -7200),
     (117, 4320), (130, 3600)] := by decide +kernel

set_option maxHeartbeats 15000000 in
theorem row12 : row 12 =
    [(4, 60), (6, 1360), (7, 5760), (8, 23820), (9, 49536), (10, 87168),
     (11, 87552), (12, 36544), (28, -360), (30, -2640), (31, -11520), (32, -42576),
     (33, -86784), (34, -154848), (35, -162432), (36, -71040), (42, -4480), (43, -9600),
     (44, -28800), (45, -51584), (46, -105024), (47, -97536), (48, -47872), (52, 60),
     (54, -2640), (55, -9600), (56, 840), (57, 2304), (58, 36576), (59, 49920),
     (60, 33024), (67, -11520), (68, -28800), (69, 2304), (70, 124800), (71, 104064),
     (72, 47616), (78, 1360), (80, -42576), (81, -51584), (82, 36576), (83, 104064),
     (84, 58752), (91, 5760), (93, -86784), (94, -105024), (95, 49920), (96, 47616),
     (104, 23820), (106, -154848), (107, -97536), (108, 33024), (117, 49536), (119, -162432),
     (120, -47872), (130, 87168), (132, -71040), (143, 87552), (156, 36544)] := by decide +kernel

end Turns.Reciprocal
