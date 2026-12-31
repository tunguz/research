import Turns.Leading
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Weighted initial forms for the shared eigenvalue chart ux = 1

We use actual norms throughout, so no discrete valuation or ramification
bound is needed. The product EI has its own upper bound. Factoring out
min(a,b) copies of EI from E^a I^b realizes the endpoint interpolation in
the nonunit chart without taking a logarithm at zero.
-/
namespace Turns.Reversal.Shared.Ux
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma add_lt {x y : K} {u : ℝ} (hx : ‖x‖ < u) (hy : ‖y‖ < u) :
    ‖x + y‖ < u := (norm_add_le_max _ _).trans_lt (max_lt hx hy)

lemma sub_lt {x y : K} {u : ℝ} (hx : ‖x‖ < u) (hy : ‖y‖ < u) :
    ‖x - y‖ < u := by rw [sub_eq_add_neg]; exact add_lt hx (by rwa [norm_neg])

lemma same_norm {x y : K} {u : ℝ} (hx : ‖x‖ = u) (hy : ‖x - y‖ < u) : ‖y‖ = u := by
  have h : ‖x‖ ≠ ‖-(x - y)‖ := by rw [norm_neg,hx]; exact hy.ne'
  have e := norm_add_eq_max_of_norm_ne_norm h
  rwa [norm_neg, ← sub_eq_add_neg, sub_sub_cancel, hx, max_eq_left hy.le] at e

lemma unit_three (h₃ : ‖(3 : K)‖ < 1) (n : ℤ) : ‖(3 : K) * n + 1‖ = 1 := by
  have hu : ‖(3 : K) * n‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K n)).trans_lt h₃
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne),
    norm_one, max_eq_right hu.le]

structure Grade where
  degree : ℕ
  strict : Bool
  deriving DecidableEq

def Grade.mul (a b : Grade) : Grade := ⟨a.degree + b.degree, a.strict || b.strict⟩
def Grade.pow (a : Grade) (n : ℕ) : Grade :=
  ⟨a.degree * n, a.strict && decide (n ≠ 0)⟩

structure Has (s : ℝ) (x : K) (g : Grade) : Prop where
  le : ‖x‖ ≤ s ^ g.degree
  lt : g.strict = true → ‖x‖ < s ^ g.degree

omit [IsUltrametricDist K] in
theorem has_le {s : ℝ} {x : K} {n : ℕ} (h : ‖x‖ ≤ s^n) : Has s x ⟨n,false⟩ :=
  ⟨h, by simp⟩

omit [IsUltrametricDist K] in
theorem has_lt {s : ℝ} {x : K} {n : ℕ} (h : ‖x‖ < s^n) : Has s x ⟨n,true⟩ :=
  ⟨h.le, fun _ => h⟩

omit [IsUltrametricDist K] in
theorem Has.mul {s : ℝ} (hs : 0 < s) {x y : K} {a b : Grade}
    (ha : Has s x a) (hb : Has s y b) : Has s (x * y) (a.mul b) := by
  constructor
  · simp only [norm_mul, Grade.mul, pow_add]
    exact mul_le_mul ha.le hb.le (norm_nonneg _) (pow_nonneg hs.le _)
  · simp only [norm_mul, Grade.mul, pow_add, Bool.or_eq_true]
    rintro (h | h)
    · exact (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (ha.lt h) (pow_pos hs _))
    · exact (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (hb.lt h) (pow_pos hs _))

omit [IsUltrametricDist K] in
theorem Has.pow {s : ℝ} {x : K} {a : Grade} (ha : Has s x a) (n : ℕ) :
    Has s (x ^ n) (a.pow n) := by
  constructor
  · simp only [norm_pow, Grade.pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) ha.le n
  · simp only [norm_pow, Grade.pow, pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨h, hn⟩
    exact pow_lt_pow_left₀ (ha.lt h) (norm_nonneg _) hn

structure Weight where
  ei : Grade
  e : Grade
  t : Grade
  r : Grade
  y : Grade
  i : Grade

structure X (K : Type*) where
  e : K
  t : K
  r : K
  y : K
  i : K

structure Good (s : ℝ) (x : X K) (w : Weight) : Prop where
  ei : Has s (x.e * x.i) w.ei
  e : Has s x.e w.e
  t : Has s x.t w.t
  r : Has s x.r w.r
  y : Has s x.y w.y
  i : Has s x.i w.i

structure Mon where
  c : ℤ
  e : ℕ
  t : ℕ
  r : ℕ
  y : ℕ
  i : ℕ
  deriving DecidableEq

def Mon.grade (m : Mon) (w : Weight) : Grade :=
  let k := min m.e m.i
  (((w.ei.pow k).mul (w.e.pow (m.e-k))).mul (w.t.pow m.t)).mul (w.r.pow m.r) |>.mul
    (w.y.pow m.y) |>.mul (w.i.pow (m.i-k))

def Mon.bare (m : Mon) (x : X K) : K :=
  x.e ^ m.e * x.t ^ m.t * x.r ^ m.r * x.y ^ m.y * x.i ^ m.i

def Mon.eval (m : Mon) (x : X K) : K := m.c * m.bare x

omit [IsUltrametricDist K] in
theorem Mon.has {s : ℝ} (hs : 0 < s) {x : X K} {w : Weight} (h : Good s x w)
    (m : Mon) : Has s (m.bare x) (m.grade w) := by
  let k := min m.e m.i
  have he : k + (m.e - k) = m.e := Nat.add_sub_of_le (min_le_left _ _)
  have hi : k + (m.i - k) = m.i := Nat.add_sub_of_le (min_le_right _ _)
  have e : m.bare x =
      (x.e*x.i)^k * x.e^(m.e-k) * x.t^m.t * x.r^m.r * x.y^m.y * x.i^(m.i-k) := by
    rw [Mon.bare, ← he, ← hi, pow_add, pow_add, mul_pow, he, hi]
    ring
  rw [e]
  exact Has.mul hs (Has.mul hs (Has.mul hs (Has.mul hs (Has.mul hs (h.ei.pow k)
    (h.e.pow (m.e-k))) (h.t.pow m.t)) (h.r.pow m.r)) (h.y.pow m.y)) (h.i.pow (m.i-k))

/-- Preserve lower terms exactly. For a tie reduce the coefficient to 0, 1 or 2. -/
def Mon.keep (w : Weight) (d : ℕ) (m : Mon) : Option Mon :=
  if (m.grade w).degree < d then some m
  else if d < (m.grade w).degree ∨ (m.grade w).strict then none
  else if m.c % 3 = 0 then none
  else some {m with c := m.c % 3}

theorem Mon.discard {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (h₃ : ‖(3 : K)‖ < 1)
    {x : X K} {w : Weight} (h : Good s x w) (d : ℕ) (m : Mon) :
    ‖m.eval x - ((m.keep w d).map (·.eval x)).getD 0‖ < s ^ d := by
  have hb := Mon.has hs h m
  have hpos := pow_pos hs d
  unfold Mon.keep
  split
  · simpa using hpos
  next hn =>
    have hd : d ≤ (m.grade w).degree := le_of_not_gt hn
    have hle := hb.le.trans (pow_le_pow_of_le_one hs.le hs1.le hd)
    have hm : ‖(↑m.c - (↑(m.c % 3) : K)) * m.bare x‖ < s ^ d := by
      have hdiff : (↑m.c : K) - ↑(m.c % 3) = 3 * ↑(m.c / 3) := by
        have h := congrArg (fun z : ℤ => (z : K)) (show m.c - m.c % 3 = 3 * (m.c / 3) by omega)
        simpa using h
      rw [hdiff, norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt
        (mul_lt_of_lt_one_left hpos
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _)).trans_lt h₃))
    split
    · next hgt =>
      have hlt : ‖m.bare x‖ < s ^ d := by
        rcases hgt with hgt | hgt
        · exact hb.le.trans_lt (pow_lt_pow_right_of_lt_one₀ hs hs1 hgt)
        · exact (hb.lt hgt).trans_le (pow_le_pow_of_le_one hs.le hs1.le hd)
      simp only [Option.map_none, Option.getD_none, sub_zero, Mon.eval, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one K _)).trans_lt hlt
    · split
      · next hzero =>
        rw [hzero, Int.cast_zero, sub_zero] at hm
        simpa only [Option.map_none, Option.getD_none, sub_zero, Mon.eval] using hm
      · rw [sub_mul] at hm
        exact hm

def eval (x : X K) (p : List Mon) : K := (p.map (·.eval x)).sum

theorem discard {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (h₃ : ‖(3 : K)‖ < 1)
    {x : X K} {w : Weight} (h : Good s x w) (d : ℕ) (p : List Mon) :
    ‖eval x p - eval x (p.filterMap (Mon.keep w d))‖ < s ^ d := by
  induction p with
  | nil => simpa [eval] using pow_pos hs d
  | cons a p ih =>
    have e := add_lt (a.discard hs hs1 h₃ h d) ih
    cases he : a.keep w d <;> simp only [he, Option.map_none, Option.getD_none, Option.map_some,
      Option.getD_some, sub_zero, List.filterMap_cons, eval, List.map_cons, List.sum_cons] at e ⊢
    · rw [add_sub_assoc]; exact e
    · rw [add_sub_add_comm]; exact e

end Turns.Reversal.Shared.Ux
