import Turns.EulerProduct
import Turns.PressureEuler
import Turns.Leading
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The repeated pole, strictness at the second scale

For a power series with constant coefficient one whose higher coefficients are
individually small, the logarithmic derivative tends to zero along each fixed
three-power ray. The proof uses the Euler parameters. Given a precision there
are only finitely many potentially relevant divisors with small three-part.
This works even for a nondiscrete value group and needs no uniform lower bound
on the positive valuations of the input coefficients.
-/

namespace Turns.Repeated

open PowerSeries IsUltrametricDist Finset Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem mul_le_lt {x y z : ℝ} (hy : 0 ≤ y) (hx : x ≤ 1) (ht : y < z) :
    x * y < z := (mul_le_of_le_one_left hy hx).trans_lt ht

theorem norm_int_unit (h₃ : ‖(3 : K)‖ < 1) {z : ℤ} (hz : ¬ 3 ∣ z) :
    ‖(z : K)‖ = 1 := by
  have h : IsCoprime (3 : ℤ) z :=
    Int.isCoprime_iff_nat_coprime.mpr (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun hd => hz (Int.natAbs_dvd_natAbs.mp hd)))
  obtain ⟨a,b,he⟩ := h
  refine le_antisymm (norm_intCast_le_one K z) (le_of_not_gt ?_)
  intro hz'
  have ha : ‖(a : K) * 3‖ < 1 := by
    rw [norm_mul]
    exact mul_le_lt (norm_nonneg _) (norm_intCast_le_one K a) h₃
  have hb : ‖(b : K) * z‖ < 1 := by
    rw [norm_mul]
    exact mul_le_lt (norm_nonneg _) (norm_intCast_le_one K b) hz'
  have ht := (norm_add_le_max _ _).trans_lt (max_lt ha hb)
  rw [show (a : K) * 3 + (b : K) * z = 1 by simpa using congrArg (Int.cast : ℤ → K) he, norm_one] at ht
  exact lt_irrefl _ ht

theorem norm_sub_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

theorem norm_finset_sum_lt {ι : Type*} {x : ι → K} {r : ℝ} (hr : 0 < r)
    (s : Finset ι) (h : ∀ i ∈ s, ‖x i‖ < r) : ‖∑ i ∈ s, x i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (norm_add_le_max _ _).trans_lt
      (max_lt (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj))))

open Euler

/-- Successive removal of factors preserves smallness in every positive degree. -/
private theorem partial_small {A : PowerSeries K}
    (hs : ∀ n : ℕ, 0 < n → ‖coeff n A‖ < 1) (d n : ℕ) (hn : 0 < n) :
    ‖coeff n (partialProduct A d)‖ < 1 := by
  induction d generalizing n with
  | zero => simp [partialProduct, coeff_one, hn.ne']
  | succ d ih =>
    have ha : ‖parameters A (d+1)‖ < 1 := by
      rw [parameters, map_sub]
      exact norm_sub_lt (ih _ (Nat.succ_pos _)) (hs _ (Nat.succ_pos _))
    rw [partialProduct_succ, mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_X_pow']
    apply norm_sub_lt (ih _ hn)
    split
    · rw [coeff_mul_C, norm_mul]
      apply mul_le_lt (norm_nonneg _) _ ha
      rcases Nat.eq_zero_or_pos (n-(d+1)) with he | he
      · rw [he, coeff_zero_eq_constantCoeff_apply, partialProduct_one, norm_one]
      · exact (ih _ he).le
    · simp

theorem parameters_small {A : PowerSeries K}
    (hs : ∀ n : ℕ, 0 < n → ‖coeff n A‖ < 1) (d : ℕ) :
    ‖parameters A d‖ < 1 := by
  cases d with
  | zero => simp [parameters]
  | succ d =>
    rw [parameters, map_sub]
    exact norm_sub_lt (partial_small hs d _ (Nat.succ_pos _)) (hs _ (Nat.succ_pos _))

private theorem long_divisor {d D k r : ℕ} (hp : 0 < D) (hd : d ∣ D * 3 ^ r)
    (hl : D * 3 ^ k < d) : 3 ^ k ∣ d := by
  have hc := Nat.ordCompl_dvd_ordCompl_of_dvd hd 3
  rw [Nat.mul_comm D _, Nat.ordCompl_self_pow_mul _ _ Nat.prime_three] at hc
  have he : d / 3 ^ d.factorization 3 ∣ D := hc.trans (Nat.ordCompl_dvd D 3)
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (show d ≠ 0 by omega)).mpr
  by_contra! h
  have hu := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 3 by decide) h.le)
    (Nat.le_of_dvd hp he)
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.mul_comm] at hu
  exact hl.not_ge hu

/-- Large divisors are paid for by the factor d. For small divisors the
exponents tend to infinity uniformly on the finite set that remains. -/
theorem poleGhost_tends (h₃ : ‖(3 : K)‖ < 1)
    (α : ℕ → K) (hα : ∀ n, ‖α n‖ < 1) (D : ℕ) (hD : 0 < D) :
    Tendsto (fun r : ℕ => ‖poleGhost α (D * 3 ^ r)‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε h₃
  choose m hm using fun d => exists_pow_lt_of_lt_one hε (hα d)
  let B := (range (D * 3 ^ k + 1)).sup (fun d => m d * d)
  filter_upwards [eventually_ge_atTop B] with r hr
  rw [Real.dist_eq, sub_zero, abs_norm, poleGhost]
  refine norm_finset_sum_lt hε _ ?_
  intro d hd
  rw [norm_mul, norm_pow]
  rcases le_or_gt d (D * 3 ^ k) with h | h
  · have hbound : m d * d ≤ B := Finset.le_sup (f := fun i => m i * i)
      (mem_range.mpr (Nat.lt_succ_of_le h))
    have hpow : m d ≤ D * 3 ^ r / d :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd)).mpr
        (((hbound.trans hr).trans (Nat.lt_pow_self (by decide : 1 < 3)).le).trans
          (Nat.le_mul_of_pos_left _ hD))
    exact mul_le_lt (pow_nonneg (norm_nonneg _) _) (norm_natCast_le_one K d)
      ((pow_le_pow_of_le_one (norm_nonneg _) (hα d).le hpow).trans_lt (hm d))
  · obtain ⟨t,ht⟩ := long_divisor hD (Nat.dvd_of_mem_divisors hd) h
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hα d).le))
    rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (norm_natCast_le_one K t)).trans_lt hk

theorem logderiv_tends (h₃ : ‖(3 : K)‖ < 1) {A V : PowerSeries K}
    (hA : constantCoeff A = 1) (hs : ∀ n : ℕ, 0 < n → ‖coeff n A‖ < 1)
    (hv : V * A = X * derivative A) (D : ℕ) (hD : 0 < D) :
    Tendsto (fun r : ℕ => ‖coeff (D * 3 ^ r) V‖) atTop (𝓝 0) := by
  simp only [coeff_eq_neg_poleGhost hA hv, norm_neg]
  exact poleGhost_tends h₃ _ (parameters_small hs) D hD

/-- The pressure rows use indices 2n while V is indexed by n. The ray
n = 2 · 3^r avoids every pressure zero modulo 3. -/
theorem strict_scale [CharZero K] (h₃ : ‖(3 : K)‖ < 1) {A V : PowerSeries K}
    (hA : constantCoeff A = 1) (hs : ∀ n : ℕ, 0 < n → ‖coeff n A‖ < 1)
    (hv : V * A = X * derivative A) {Q y : K} (hQ : Q ≠ 0)
    (hm : ∀ n : ℕ, 2 ≤ n → coeff n V = -3 * (Q * (Pressure.z (2*n) : K) * y ^ n)) :
    ‖y‖ < 1 := by
  have hlim := logderiv_tends h₃ hA hs hv 2 (by decide)
  have hp : 0 < ‖(3 : K)‖ * ‖Q‖ :=
    mul_pos (norm_pos_iff.mpr (by norm_num)) (norm_pos_iff.mpr hQ)
  obtain ⟨r,hr⟩ := (hlim.eventually_lt_const hp).exists
  have hn : 2 ≤ 2 * 3 ^ r := Nat.le_mul_of_pos_right _ (by positivity)
  rw [hm _ hn, show 2 * (2 * 3 ^ r) = 4 * 3 ^ r by ring, norm_mul, norm_neg,
    norm_mul, norm_mul, norm_pow, norm_int_unit h₃ (Pressure.z_unit r), mul_one,
    ← mul_assoc] at hr
  by_contra! h
  exact hr.not_ge (le_mul_of_one_le_right hp.le (one_le_pow₀ h))

end Turns.Repeated

