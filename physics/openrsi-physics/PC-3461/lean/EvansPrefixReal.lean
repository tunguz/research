import EvansAbel

/-! Lower bounds for the real coefficients of the differential
inequality from the integer row tests, retaining the diagonal sign. -/
open Finset Set
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Pack

def mag (T : System) (i j k : Fin 20) :=
  if j = i then T.a i j k else |T.a i j k|
def weight (D : Cubic) (i : Fin 20) (n : Fin 4) : ℝ := D n i / (10^8:ℝ)
def rate (n : Fin 4) : ℝ := 3/4 + n.val
def margin (T : System) (D : Cubic) (i k : Fin 20) (n : Fin 4) :=
  nextCoeff T.g k * rate n * weight D i n - ∑ j, mag T i j k * weight D j n

theorem weight_nonneg (D : Cubic) (i n) : 0 ≤ weight D i n := by unfold weight; positivity

variable {T : System} {D : Cubic} {a : Grid} {g : Row}

theorem Tracks.max (h : Tracks T a g) (i j k) : S*mag T i j k ≤ (maxEntry a i j k:ℝ) := by
  have hl := h.mat i j k
  unfold mag maxEntry
  split
  · push_cast
    linarith [(abs_le.mp hl).2]
  · rw [Int.cast_add, Int.cast_abs, Int.cast_ofNat, ← abs_of_pos Spos, ← abs_mul]
    have hx := abs_sub_le (S*T.a i j k) (a i j k:ℝ) 0
    rw [sub_zero, sub_zero] at hx
    exact hx.trans (add_le_add_left hl _ |>.trans_eq (add_comm _ _))

theorem Tracks.min (h : Tracks T a g) (k) :
    ((nextCoeff g k:ℤ):ℝ)-2 ≤ S * nextCoeff T.g k := by
  unfold nextCoeff
  split
  · rename_i e
    linarith [(abs_le.mp (h.den ⟨k.val+1,e⟩)).1]
  · norm_num

theorem Tracks.score (h : Tracks T a g) (i k : Fin 20) (n : Fin 4) :
    (Pack.score D a g i k n : ℝ) ≤ (4*S*10^8) * margin T D i k n := by
  have hu := mul_le_mul_of_nonneg_right (h.min k)
    (by positivity : 0 ≤ (3+4*(n.val:ℝ)) * (D n i : ℝ))
  rw [Pack.score, s20_spec, margin, mul_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_sub, Int.cast_ofNat, Int.cast_add, Int.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  apply sub_le_sub
  · unfold rate weight
    linarith only [hu]
  · rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro j _
    rw [Int.cast_mul, Int.cast_natCast]
    have hx := mul_le_mul_of_nonneg_right (h.max i j k) (Nat.cast_nonneg (α := ℝ) (D n j))
    unfold weight
    linarith only [hx]

theorem Tracks.prefix (h : Tracks T a g) (hs : enough D a g) (i) (m : Fin 22) :
    1 ≤ partials (m.val+1) (margin T D i) := by
  have he := hs i m
  simp only [s20_spec, s4_spec] at he
  apply (mul_le_mul_iff_right₀ (by have := Spos; positivity : 0 < 4*S*10^8)).mp
  rw [mul_one, partials, mul_sum]
  have he' := (Int.cast_le (R := ℝ)).mpr he
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_sum,
    Int.cast_ite, Int.cast_zero, unitScale, Nat.cast_pow, Nat.cast_ofNat] at he'
  apply he'.trans
  apply sum_le_sum
  intro k _
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  split
  · exact h.score i k n
  · simp

def Leading (T : System) (D : Cubic) : Prop :=
  ∀ i, ∑ j, mag T i j 0 * weight D j 0 ≤ 0

theorem compare_margin (h : Tracks T a g) (hs : enough D a g) (he : Leading T D)
    (i : Fin 20) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x ≤ ∑ k, ∑ n, margin T D i k n * x^(k.val+n.val) := by
  apply prefix_positive _ _ (h.prefix hs i) hx
  change 0 ≤ T.g 1 * _ * _ - _
  rw [T.gone, zero_mul, zero_mul, zero_sub]
  exact neg_nonneg.mpr (he i)

#print axioms Tracks.prefix
#print axioms compare_margin
end PC3461.Evans.Pack
