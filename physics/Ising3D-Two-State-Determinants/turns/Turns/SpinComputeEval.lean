import Turns.SpinComputeWalk
import Turns.SpinComputeDigit
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Certified coefficient recovery for reduced spinor moment polynomials

Every degree-k monomial has an exponent key i = mdeg + 17*ndeg + 289*ddeg.
For k ≤ 16 this determines the three exponents and the complementary
exponent of a. Each perpendicular step gives six terms in the quaternion
basis. The four perpendicular choices and one straight continuation
bound each intermediate coefficient by 25^k. Thus a single evaluation at
(1, B, B^17, B^289), with B = 2^80, recovers all signed coefficients.

The proof uses the same abstract Model for both the packed integer and
an arbitrary commutative ring. A simultaneous induction controls the
support, magnitude and evaluation of the coefficient array in each model.
-/

namespace Turns.SpinCompute

/-- Advance the exponent key by r. -/
def shift (r : ℕ) (f : ℕ → ℤ) (i : ℕ) := if r ≤ i then f (i-r) else 0
def coeff : Weights (ℕ → ℤ) :=
  ⟨fun i => if i = 0 then 1 else 0, shift 0, shift 1, shift 17, shift 289⟩

variable {R : Type} [CommRing R]

def degree (i : ℕ) := i % 17 + i / 17 % 17 + i / 289

private theorem degree_eq (i : ℕ) :
    degree i = i % 17 + i / 17 % 17 + i / 17 / 17 := by
  rw [Nat.div_div_eq_div_mul]
  rfl

structure Model (R : Type) [CommRing R] where
  a : R
  m : R
  n : R
  d : R
  w : ℕ → ℕ → R
  start : w 0 0 = 1
  stepA : ∀ k i, k < 16 → degree i ≤ k → w (k+1) (i+0) = a * w k i
  stepM : ∀ k i, k < 16 → degree i ≤ k → w (k+1) (i+1) = m * w k i
  stepN : ∀ k i, k < 16 → degree i ≤ k → w (k+1) (i+17) = n * w k i
  stepD : ∀ k i, k < 16 → degree i ≤ k → w (k+1) (i+289) = d * w k i

def Model.t (M : Model R) := numeric M.a M.m M.n M.d

open Finset

variable {M : Model R} {n : ℕ} {C D : ℤ} {f g : ℕ → ℤ} {p q : R}
structure Valid (M : Model R) (n : ℕ) (C : ℤ) (f : ℕ → ℤ) (p : R) : Prop where
  bound : ∀ i, |f i| ≤ C
  supp : ∀ i, n < degree i → f i = 0
  eval : p = ∑ i ∈ range (289*n+1), (f i : R) * M.w n i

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

theorem Valid.step (h : Valid M n C f p) (hn : n < 16) (r : ℕ)
    (hr : r = 0 ∨ r = 1 ∨ r = 17 ∨ r = 289) (a : R)
    (ha : ∀ n i, n < 16 → degree i ≤ n → M.w (n+1) (i+r) = a * M.w n i) :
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
      simp only [degree_eq] at *
      omega
    · rfl
  · have he : 289*(n+1)+1 = r + (289*(n+1)+1-r) := by omega
    rw [he, sum_range_add]
    rw [sum_eq_zero (s := range r) (by
      intro i hi
      simp [shift, not_le.mpr (mem_range.mp hi)])]
    rw [zero_add, h.eval, mul_sum]
    calc
      _ = ∑ i ∈ range (289*n+1), ((shift r f (r+i) : ℤ) : R) * M.w (n+1) (r+i) := by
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
        have hz := h.supp i (by rw [degree_eq]; omega)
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

theorem straight (h : Correct M n C f p) (hn : n < 16) :
    Correct M (n+1) C (act coeff.a f) (act M.t.a p) :=
  ⟨h.w.step hn 0 (by decide) _ M.stepA,
   h.x.step hn 0 (by decide) _ M.stepA,
   h.y.step hn 0 (by decide) _ M.stepA,
   h.z.step hn 0 (by decide) _ M.stepA⟩

theorem weightM (h : Correct M n C f p) (hn : n < 16) :
    Correct M (n+1) C (act coeff.m f) (act M.t.m p) :=
  ⟨h.w.step hn 1 (by decide) _ M.stepM,
   h.x.step hn 1 (by decide) _ M.stepM,
   h.y.step hn 1 (by decide) _ M.stepM,
   h.z.step hn 1 (by decide) _ M.stepM⟩

theorem weightN (h : Correct M n C f p) (hn : n < 16) :
    Correct M (n+1) C (act coeff.n f) (act M.t.n p) :=
  ⟨h.w.step hn 17 (by decide) _ M.stepN,
   h.x.step hn 17 (by decide) _ M.stepN,
   h.y.step hn 17 (by decide) _ M.stepN,
   h.z.step hn 17 (by decide) _ M.stepN⟩

theorem weightD (h : Correct M n C f p) (hn : n < 16) :
    Correct M (n+1) C (act coeff.d f) (act M.t.d p) :=
  ⟨h.w.step hn 289 (by decide) _ M.stepD,
   h.x.step hn 289 (by decide) _ M.stepD,
   h.y.step hn 289 (by decide) _ M.stepD,
   h.z.step hn 289 (by decide) _ M.stepD⟩

theorem empty (M : Model R) (n : ℕ) (h : 0 ≤ C) : Correct M n C zero zero :=
  ⟨Valid.zero _ _ h, Valid.zero _ _ h, Valid.zero _ _ h, Valid.zero _ _ h⟩

theorem extend (hn : n < 16) (u : ℕ)
    {f₀ f₁ f₂ f₃ f₄ f₅ : Spinor (ℕ → ℤ)} {p₀ p₁ p₂ p₃ p₄ p₅ : Spinor R}
    (h₀ : Correct M n (25^n) f₀ p₀) (h₁ : Correct M n (25^n) f₁ p₁)
    (h₂ : Correct M n (25^n) f₂ p₂) (h₃ : Correct M n (25^n) f₃ p₃)
    (h₄ : Correct M n (25^n) f₄ p₄) (h₅ : Correct M n (25^n) f₅ p₅) :
    Correct M (n+1) (25^(n+1))
      (join coeff u f₀ f₁ f₂ f₃ f₄ f₅) (join M.t u p₀ p₁ p₂ p₃ p₄ p₅) := by
  let d : ℤ := 25^n
  let e := (d+d)+(d+d)
  rw [show (25 : ℤ)^(n+1) = d + (((e+e)+(e+e))+(e+e)) by unfold e d; ring]
  match u with
  | 0 =>
    have a := (h₂.add h₃).add (h₄.add h₅)
    have b := h₂.add h₃.opp
    have c := h₄.add h₅.opp
    have cr := b.leftZ.add c.leftY.opp
    have dr := a.leftX.add (b.leftY.add c.leftZ)
    exact (h₀.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))
  | 1 =>
    have a := (h₂.add h₃).add (h₄.add h₅)
    have b := h₂.add h₃.opp
    have c := h₄.add h₅.opp
    have cr := b.leftZ.opp.add c.leftY
    have dr := a.leftX.opp.add (b.leftY.add c.leftZ)
    exact (h₁.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))
  | 2 =>
    have a := (h₄.add h₅).add (h₀.add h₁)
    have b := h₄.add h₅.opp
    have c := h₀.add h₁.opp
    have cr := b.leftX.add c.leftZ.opp
    have dr := a.leftY.add (b.leftZ.add c.leftX)
    exact (h₂.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))
  | 3 =>
    have a := (h₄.add h₅).add (h₀.add h₁)
    have b := h₄.add h₅.opp
    have c := h₀.add h₁.opp
    have cr := b.leftX.opp.add c.leftZ
    have dr := a.leftY.opp.add (b.leftZ.add c.leftX)
    exact (h₃.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))
  | 4 =>
    have a := (h₀.add h₁).add (h₂.add h₃)
    have b := h₀.add h₁.opp
    have c := h₂.add h₃.opp
    have cr := b.leftY.add c.leftX.opp
    have dr := a.leftZ.add (b.leftX.add c.leftY)
    exact (h₄.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))
  | _+5 =>
    have a := (h₀.add h₁).add (h₂.add h₃)
    have b := h₀.add h₁.opp
    have c := h₂.add h₃.opp
    have cr := b.leftY.opp.add c.leftX
    have dr := a.leftZ.opp.add (b.leftX.add c.leftY)
    exact (h₅.straight hn).add (((a.add cr).weightM hn).add
      ((a.add cr.opp).weightD hn) |>.add (dr.opp.weightN hn))

theorem suffix_correct (M : Model R) (k d u : ℕ) (hk : k < 16) :
    Correct M (k+1) (25^(k+1)) (suffix coeff k d u) (suffix M.t k d u) := by
  have nonneg (i : ℕ) : 0 ≤ (25 : ℤ)^i := pow_nonneg (by decide) _
  induction k generalizing d u with
  | zero =>
    rw [suffix, suffix]
    split
    · have E := empty M 0 (nonneg 0)
      have I : Correct M 0 (25^0) (initial coeff) (initial M.t) := by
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

theorem walk_valid (M : Model R) (hn : 0 < n) (hn' : n ≤ 16) :
    Valid M n (25^n) (walk coeff n) (walk M.t n) := by
  cases n with
  | zero => omega
  | succ k => exact (Correct.suffix_correct M k (origin+1) 0 (by omega)).w


def packedModel : Model ℤ where
  a := 1
  m := radix
  n := radix^17
  d := radix^289
  w _ i := radix^i
  start := pow_zero _
  stepA := by intros; simp
  stepM := by intros; rw [pow_succ, mul_comm]
  stepN := by intros; rw [pow_add, mul_comm]
  stepD := by intros; rw [pow_add, mul_comm]

def monomial (a m n d : R) (k i : ℕ) :=
  a^(k-degree i) * m^(i%17) * n^(i/17%17) * d^(i/289)

def polynomialModel (a m n d : R) : Model R where
  a := a
  m := m
  n := n
  d := d
  w := monomial a m n d
  start := by simp [monomial]
  stepA := by
    intro k i hk hi
    unfold monomial
    rw [add_zero, show k+1-degree i = (k-degree i)+1 by omega, pow_succ]
    ring
  stepM := by
    intro k i hk hi
    unfold monomial
    have hs : k+1-degree (i+1) = k-degree i := by simp only [degree_eq] at *; omega
    unfold degree at hi
    rw [hs, show (i+1)%17 = i%17+1 by omega,
      show (i+1)/17%17 = i/17%17 by omega,
      show (i+1)/289 = i/289 by omega, pow_succ]
    ring
  stepN := by
    intro k i hk hi
    unfold monomial
    have hs : k+1-degree (i+17) = k-degree i := by simp only [degree_eq] at *; omega
    unfold degree at hi
    rw [hs, show (i+17)%17 = i%17 by omega,
      show (i+17)/17%17 = i/17%17+1 by omega,
      show (i+17)/289 = i/289 by omega, pow_succ]
    ring
  stepD := by
    intro k i hk hi
    unfold monomial
    have hs : k+1-degree (i+289) = k-degree i := by simp only [degree_eq] at *; omega
    unfold degree at hi
    rw [hs, show (i+289)%17 = i%17 by omega,
      show (i+289)/17%17 = i/17%17 by omega,
      show (i+289)/289 = i/289+1 by omega, pow_succ]
    ring

def packed (k : ℕ) := walk (numeric (1 : ℤ) radix (radix^17) (radix^289)) k
def packedRow (k : ℕ) := ((List.range (289*k+1)).map fun i => (i, digit (packed k) i)).filter
  fun p => p.2 != 0

theorem unpack (hn : 0 < n) (hn' : n ≤ 16) (k : ℕ) :
    digit (packed n) k = walk coeff n k := by
  have h := walk_valid packedModel hn hn'
  have eq : packed n = ∑ i ∈ range (289*n+1), walk coeff n i * radix^i := by
    simpa only [Int.cast_id, packed, Model.t, packedModel] using h.eval
  rw [eq]
  apply digit_sum
  · intro i
    exact le_trans (h.bound i) (pow_le_pow_right₀ (by decide) hn')
  · intro i hi
    apply h.supp
    rw [degree_eq]
    omega

def evalRow (a m n d : R) (k : ℕ) (xs : List (ℕ × ℤ)) :=
  (xs.map fun p => (p.2 : R) * monomial a m n d k p.1).sum

theorem evalRow_filter (a m n d : R) (k : ℕ) (xs : List (ℕ × ℤ)) :
    evalRow a m n d k (xs.filter fun p => p.2 != 0) = evalRow a m n d k xs := by
  unfold evalRow
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.2 = 0 <;> simp [h, ih]

/-- Recover the entire closed-walk half-trace over any commutative ring. -/
theorem eval_walk (a m n d : R) {k : ℕ} (hn : 0 < k) (hn' : k ≤ 16) :
    walk (numeric a m n d) k = evalRow a m n d k (packedRow k) := by
  rw [packedRow, evalRow_filter]
  have e := (walk_valid (polynomialModel a m n d) hn hn').eval
  have h := List.sum_toFinset
    (fun i => (walk coeff k i : R) * monomial a m n d k i) (List.nodup_range : (List.range (289*k+1)).Nodup)
  rw [show (List.range (289*k+1)).toFinset = range (289*k+1) by ext i; simp] at h
  exact e.trans (h.trans (by
    simp only [evalRow, List.map_map, Function.comp_def, unpack hn hn']))

end Turns.SpinCompute
