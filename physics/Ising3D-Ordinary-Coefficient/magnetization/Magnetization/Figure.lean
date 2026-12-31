import Magnetization.NegativeBinomial
import Magnetization.Pairs

/-!
# Figure 1

The two cumulative distributions are evaluated in thousandths of a TeX point
along the 116-point axis. The integers in `printed` transcribe the initial
ordinates and the 40 subsequent steps in the manuscript. All rounding is
checked by exact integer division, using common denominators for both sums.
-/

open Polynomial Finset
namespace Magnetization.Figure

/-- Column and two ordinates in thousandths of a point. -/
def printed : List (ℕ × ℕ × ℕ) :=
  [(11, 25, 2), (12, 56, 7), (13, 116, 17), (14, 225, 38),
   (15, 415, 84), (16, 727, 173), (17, 1217, 339), (18, 1952, 629),
   (19, 3008, 1112), (20, 4470, 1879), (21, 6420, 3043), (22, 8930, 4731),
   (23, 12059, 7080), (24, 15840, 10214), (25, 20276, 14237), (26, 25338, 19204),
   (27, 30962, 25116), (28, 37055, 31903), (29, 43498, 39424), (30, 50156, 47479),
   (31, 56885, 55822), (32, 63544, 64183), (33, 70002, 72297), (34, 76143, 79925),
   (35, 81874, 86877), (36, 87128, 93020), (37, 91861, 98287), (38, 96055, 102668),
   (39, 99711, 106206), (40, 102849, 108981), (41, 105502, 111093), (42, 107713, 112655),
   (43, 109530, 113778), (44, 111003, 114561), (45, 112181, 115092), (46, 113111, 115442),
   (47, 113837, 115667), (48, 114397, 115806), (49, 114823, 115890), (50, 115145, 115939),
   (51, 115384, 115967)]

private def binom (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n-k).factorial)

private theorem binom_eq (n k : ℕ) (hk : k ≤ n) : binom n k = n.choose k :=
  (Nat.choose_eq_factorial_div_factorial hk).symm

-- Column k contributes the degree-98 coefficient of (2+X)^64 (1+X)^s
-- after factoring out the X^64 for the 64 occupied pairs.
private def terms (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => terms s i + 2^(64-i) * binom 64 i * binom s (98-i)

private theorem terms_eq (s : ℕ) (hs : 98 ≤ s) {n : ℕ} (hn : n ≤ 65) :
    (terms s n : ℝ) = ∑ i ∈ range n, (2:ℝ)^(64-i) * ((64 : ℕ).choose i) * s.choose (98-i) := by
  induction n with
  | zero => simp [terms]
  | succ i ih =>
    rw [terms, Nat.cast_add, ih (by omega), sum_range_succ,
      binom_eq 64 i (by omega), binom_eq s (98-i) (by omega)]
    push_cast
    rfl

private theorem mixed (s : ℕ) (hs : 98 ≤ s) :
    (((X*(2+X))^64 * (1+X)^s : ℝ[X]).coeff 162) = (terms s 65 : ℝ) := by
  rw [mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left (by decide),
    show 162-64 = 98 by decide, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (2+X : ℝ[X]) = X+C 2 by rw [map_ofNat, add_comm], terms_eq s hs (by decide)]
  simp only [coeff_X_add_C_pow, coeff_one_add_X_pow]
  symm
  apply sum_subset (range_mono (by decide))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (show 64 < i by simp only [mem_range] at hi; omega)]
  simp

private def weightB (k : ℕ) := binom (63+k) k * terms (256-2*k) 65
private def weightA (k : ℕ) := binom (63+k) k * 2^64 * 3^(51-k)

private theorem prob_eq {k : ℕ} (hk : k ≤ 51) :
    Pairs.probability 64 162 k = (weightB k : ℝ) / binom 384 162 := by
  rw [Pairs.probability_eq _ _ _ (by decide) (by omega), weightB, Nat.cast_mul,
    binom_eq (63+k) k (by omega), binom_eq 384 162 (by decide), mixed _ (by omega),
    show 64+k-1 = 63+k by omega, div_mul_eq_mul_div]

private theorem nb_eq {k : ℕ} (hk : k ≤ 51) :
    nbWeight 64 (1/3) k = (weightA k : ℝ) / ((3^115 : ℕ) : ℝ) := by
  rw [nbWeight, multiplicity, weightA, binom_eq (63+k) k (by omega),
    show 64+k-1 = 63+k by omega, show (1 - 1/3 : ℝ) = 2/3 by norm_num]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_pow, div_pow, one_pow, show 115 = 64+k+(51-k) by omega, pow_add, pow_add]
  field_simp

private def cumul (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cumul f k + f k

private theorem cumul_eq {p : ℕ → ℝ} {f : ℕ → ℕ} {b : ℕ}
    (h : ∀ {k : ℕ}, k ≤ 51 → p k = (f k : ℝ) / b) {n : ℕ} (hn : n ≤ 52) :
    (∑ k ∈ range n, p k) = (cumul f n : ℝ) / b := by
  induction n with
  | zero => simp [cumul]
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), h (by omega), cumul, Nat.cast_add, add_div]

private def roundRatio (s a b : ℕ) := (2*s*a + b)/(2*b)

private theorem rounded (s a b : ℕ) (hb : 0 < b) :
    ⌊(s:ℝ) * ((a:ℝ)/b) + 1/2⌋₊ = roundRatio s a b := by
  rw [roundRatio, ← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  push_cast
  field_simp

private theorem checked : (List.range 41).map (fun t =>
    (11+t, roundRatio 116000 (cumul weightA (12+t)) (3^115),
      roundRatio 116000 (cumul weightB (12+t)) (binom 384 162))) = printed := by
  decide +kernel

/-- The cumulative probabilities at columns 11 through 51 reproduce
all 82 printed ordinates, including the two initial values. -/
theorem ordinates : (List.range 41).map (fun t =>
    let j := 11+t
    (j, ⌊116000 * (∑ k ∈ range (j+1), nbWeight 64 (1/3) k) + 1/2⌋₊,
      ⌊116000 * (∑ k ∈ range (j+1), Pairs.probability 64 162 k) + 1/2⌋₊)) = printed := by
  refine Eq.trans (List.map_congr_left ?_) checked
  intro t ht
  have h := List.mem_range.mp ht
  dsimp only
  rw [show 11+t+1 = 12+t by omega, cumul_eq nb_eq (by omega), cumul_eq prob_eq (by omega),
    ← Nat.cast_ofNat (R := ℝ) (n := 116000),
    rounded _ _ _ (by positivity), rounded _ _ _ (by decide +kernel)]

/-- The ordinary atom is at column 32. The negative-binomial and marked
pair weights there round to 5.74 and 7.21 percent respectively. -/
theorem legend :
    column 64 (1/3) = 32 ∧ ⌊384 * (1 - Real.sqrt (1/3))⌋₊ = 162 ∧
    ⌊10000 * nbWeight 64 (1/3) 32 + 1/2⌋₊ = 574 ∧
    ⌊10000 * Pairs.probability 64 162 32 + 1/2⌋₊ = 721 := by
  have he := Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
  have hp := Real.sqrt_nonneg (1/3)
  refine ⟨by norm_num [column], Nat.floor_eq_iff (by nlinarith) |>.mpr
    ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩, ?_⟩
  rw [nb_eq (by decide), prob_eq (by decide), ← Nat.cast_ofNat (R := ℝ) (n := 10000),
    rounded _ _ _ (by positivity), rounded _ _ _ (by decide +kernel)]
  decide +kernel

end Magnetization.Figure
