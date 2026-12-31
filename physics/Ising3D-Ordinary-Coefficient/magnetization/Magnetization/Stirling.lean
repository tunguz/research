import Ising.Shared.Foundations.Prelude

/-!
# Mass at the negative-binomial saddle

The two-sided estimate in §4 follows from a finite identity involving the three
Stirling ratios. The constants below apply also when one index stays bounded.
-/

namespace Magnetization

open Real Stirling

private lemma stirling_pos {m : ℕ} (hm : 0 < m) : 0 < stirlingSeq m :=
  lt_of_lt_of_le (by positivity) (sqrt_pi_le_stirlingSeq hm.ne')

private lemma stirling_le_one_term {m : ℕ} (hm : 0 < m) :
    stirlingSeq m ≤ stirlingSeq 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact stirlingSeq'_antitone (Nat.zero_le i)

private lemma sqrt_saddle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    √2 * √(a * (b / (a + b))) * √(2 * (a+b)) = √(2*a) * √(2*b) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (show 0 ≤ 2*a by positivity)]
  congr 1
  field_simp

/-- The binomial mass at its mean, normalized by the standard deviation. -/
theorem binomial_saddle_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let r := (k : ℝ) / (n+k)
    √2 * stirlingSeq n * stirlingSeq k *
        (√(n*r) * ((Nat.choose (n+k) k : ℝ) * r^k * (1-r)^n)) = stirlingSeq (n+k) := by
  dsimp only
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hn0 : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hk0 : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hs := sqrt_saddle hn' hk'
  have hr : 1 - (k : ℝ) / (n+k) = (n : ℝ) / (n+k) := by field_simp; ring
  rw [hr, Nat.cast_choose ℝ (Nat.le_add_left k n), Nat.add_sub_cancel_right]
  unfold stirlingSeq
  rw [Nat.cast_add, pow_add]
  simp only [div_pow]
  field_simp
  rw [← mul_div_assoc] at hs
  linear_combination hs

/-- Convert the ordinary binomial count to the negative-binomial count. -/
theorem neg_binomial_factor {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (Nat.choose (n+k-1) k : ℝ) = (1 - (k : ℝ)/(n+k)) * (Nat.choose (n+k) k : ℝ) := by
  have h := Nat.choose_mul_succ_eq (n+k-1) k
  rw [Nat.sub_add_cancel (by omega), Nat.add_sub_cancel_right] at h
  have h' : (Nat.choose (n+k-1) k : ℝ) * (n+k) = (Nat.choose (n+k) k : ℝ) * n :=
    by exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  linarith

/-- Both sides of the saddle estimate in §4. This form does not need an
upper cutoff on the radius. -/
theorem saddle_mass_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n k : ℕ), 0 < n → 0 < k →
      let r := (k : ℝ) / (n+k)
      let p := (Nat.choose (n+k-1) k : ℝ) * r^k * (1-r)^n
      c * (1-r) ≤ √(n*r) * p ∧ √(n*r) * p ≤ C * (1-r) := by
  have h1 := stirling_pos (m := 1) (by decide)
  refine ⟨√π / (√2 * stirlingSeq 1 * stirlingSeq 1), stirlingSeq 1 / (√2 * √π * √π),
    by positivity, by positivity, ?_⟩
  intro n k hn hk r p
  have hr : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < n+k)).mpr
      (le_add_of_nonneg_left (by positivity)))
  have hr0 : 0 < r := by unfold r; positivity
  let q := (Nat.choose (n+k) k : ℝ) * r^k * (1-r)^n
  have hq : 0 ≤ q := by unfold q; positivity
  have hpeq : √(n*r) * p = √(n*r) * q * (1-r) := by
    unfold p q
    rw [neg_binomial_factor hn]
    change √(n*r) * ((1-r) * _ * r^k * _) = _
    ring
  rw [hpeq]
  have hn' := stirling_pos hn
  have hk' := stirling_pos hk
  constructor
  · apply mul_le_mul_of_nonneg_right _ hr
    rw [div_le_iff₀ (by positivity), mul_comm (√(n*r) * q)]
    calc
      √π ≤ stirlingSeq (n+k) := sqrt_pi_le_stirlingSeq (by omega)
      _ = √2 * stirlingSeq n * stirlingSeq k * (√(n*r) * q) :=
        (binomial_saddle_identity hn hk).symm
      _ ≤ _ := by
        gcongr <;> first | exact stirling_le_one_term hn | exact stirling_le_one_term hk
  · apply mul_le_mul_of_nonneg_right _ hr
    rw [le_div_iff₀ (by positivity), mul_comm (√(n*r) * q)]
    calc
      _ ≤ √2 * stirlingSeq n * stirlingSeq k * (√(n*r) * q) := by
        gcongr <;> first | exact sqrt_pi_le_stirlingSeq hn.ne' | exact sqrt_pi_le_stirlingSeq hk.ne'
      _ = stirlingSeq (n+k) := binomial_saddle_identity hn hk
      _ ≤ _ := stirling_le_one_term (by omega)

/-- Uniform lower bound on the negative-binomial mass at the saddle, in
the form needed to normalize the angular integral. -/
theorem stirling_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), 0 < n → 0 < k →
      let r := (k : ℝ)/(n+k)
      r ≤ 3/4 → 1 ≤ C * √(n*r) * ((Nat.choose (n+k-1) k : ℝ) * r^k * (1-r)^n) := by
  obtain ⟨c, _, hc, _, h⟩ := saddle_mass_bounds
  refine ⟨4/c, by positivity, ?_⟩
  intro n k hn hk r hr
  rw [mul_assoc]
  calc
    _ ≤ 4 * (1-r) := by linarith
    _ = 4/c * (c * (1-r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h n k hn hk).1 (by positivity)

open Filter Topology

/-- At the symmetric saddle, the binomial mass has a sharp leading constant.
This converts the fixed-temperature moment asymptotic into the real row limit. -/
theorem tendsto_scaled_central :
    Tendsto (fun n : ℕ => Real.sqrt n * (((2*n).choose n : ℝ) / 4^n))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have h := tendsto_stirlingSeq_sqrt_pi
  have h' : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  rw [show 1 / √π = √π / (√π * √π) by field_simp]
  refine ((h.comp h').div (h.mul h) (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := stirling_pos hn
  have hid := binomial_saddle_identity hn hn
  have hr : (n:ℝ) / (n+n) = 1/2 := by field_simp; ring
  dsimp only at hid
  rw [hr, show (1:ℝ) - 1/2 = 1/2 by norm_num] at hid
  have hsp : √2 * √((n:ℝ) * (1/2)) = √n := by
    rw [← Real.sqrt_mul (by positivity), show 2 * ((n:ℝ) * (1/2)) = n by ring]
  have hpow : ((1:ℝ)/2)^n * (1/2)^n = 1 / 4^n := by
    rw [← mul_pow, show (1:ℝ)/2 * (1/2) = 1/4 by norm_num, one_div_pow]
  change stirlingSeq (n+n) / (stirlingSeq n * stirlingSeq n) = _
  rw [div_eq_iff (by positivity), two_mul, ← hid, ← hsp, div_eq_mul_one_div _ ((4:ℝ)^n), ← hpow]
  ring

end Magnetization
