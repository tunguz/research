import Turns.Decay
import Turns.Pressure
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Scaled pressure and logarithmic denominators

All bounds are over an arbitrary characteristic-zero ultrametric field.
The estimate on a logarithmic denominator is uniform in the coefficient
of any additional variable. The power paying for a factor of three is
chosen after fixing the field and the small parameter.
-/
namespace Turns.Decay
open Filter Topology IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem scaled_z (Q : K) {s : K} (hs : ‖s‖ < 1) :
    Tendsto (fun n : ℕ => ‖Q * (Pressure.z n : K) * s^n‖) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖Q‖ * ‖s‖ ^ n)
  · intro n
    rw [norm_mul, norm_pow, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one K _))
      (pow_nonneg (norm_nonneg _) _)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg s) hs).const_mul ‖Q‖

theorem scaled_z_even (Q : K) {s : K} (hs : ‖s‖ < 1) :
    Tendsto (fun n : ℕ => ‖Q * (Pressure.z (2*n) : K) * s^(2*n)‖) atTop (𝓝 0) := by
  exact (scaled_z Q hs).comp (show Tendsto (fun n : ℕ => 2*n) atTop atTop by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega)

theorem norm_natCast_three (h₃ : ‖(3 : K)‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = ‖(3 : K)‖ ^ n.factorization 3 := by
  let m := n / 3 ^ n.factorization 3
  have hc : IsCoprime (3 : ℤ) (m : ℤ) := by
    simpa only [Nat.cast_ofNat] using (Nat.coprime_ordCompl Nat.prime_three hn).cast (R := ℤ)
  have hm : ‖(m : K)‖ = 1 := by
    refine le_antisymm (norm_natCast_le_one K m) ?_
    by_contra! h
    obtain ⟨a,b,hb⟩ := hc
    have hbe := congrArg (Int.castRingHom K) hb
    simp only [map_add, map_mul, map_ofNat, map_one, Int.coe_castRingHom, Int.cast_natCast] at hbe
    have hlt : ‖(a : K) * 3 + (b : K) * m‖ < 1 := by
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one K a)).trans_lt h₃
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one K b)).trans_lt h
    rw [hbe, norm_one] at hlt
    exact lt_irrefl _ hlt
  have he : (3 : K)^n.factorization 3 * ↑m = n := by
    rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_pow, ← Nat.cast_mul,
      Nat.ordProj_mul_ordCompl_eq_self]
  calc
    _ = ‖(3 : K)^n.factorization 3 * ↑m‖ := by rw [he]
    _ = _ := by rw [norm_mul, norm_pow, hm, mul_one]

/-- Uniformity in the log denominator, including the additional division by three.
Only the *parameter* order m is bounded below. -/
theorem paid_denominator [CharZero K] (h₃ : ‖(3 : K)‖ < 1) {r : ℝ}
    (hr : 0 ≤ r) (hs : r < 1) (d : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n : ℕ, 0 < n → n ≤ m →
      r^m ≤ r^d * ‖(3:K) * n‖ := by
  obtain ⟨e,he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (by norm_num : (3:K) ≠ 0)) hs
  obtain ⟨N,hN⟩ := log_cutoff e d
  refine ⟨N, fun m hm n hn hnm => ?_⟩
  have hfac : n.factorization 3 ≤ Nat.log 3 m :=
    Nat.le_log_of_pow_le (by decide) ((Nat.le_of_dvd hn
      ((Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl _))).trans hnm)
  rw [norm_mul, norm_natCast_three h₃ hn.ne', ← pow_succ']
  calc
    _ ≤ r^(d + e * (n.factorization 3 + 1)) := by
      apply pow_le_pow_of_le_one hr hs.le
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left e (by omega)) d) (hN m hm)
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hr e) he.le _)
        (pow_nonneg hr _)

theorem scaled_pressure [CharZero K] (Q : K) {s : K} (hs : ‖s‖ < 1) (h₃ : ‖(3:K)‖ < 1) :
    Tendsto (fun n : ℕ => Q * (Pressure.coeff n : K) * s^n) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n : ℕ => (Pressure.coeff n : K) * s^n) atTop (𝓝 0) by
    simpa only [← mul_assoc, mul_zero] using h.const_mul Q
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hε hs
  obtain ⟨N,hN⟩ := paid_denominator h₃ (norm_nonneg s) hs d
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hd
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (Nat.cast_ne_zero (R := K) |>.mpr hn'.ne'))
  have hc : (n : K) * (Pressure.coeff n : K) = (Pressure.V n : K) := by
    exact_mod_cast (Pressure.V_cast n).symm
  rw [← norm_mul, ← mul_assoc, hc, norm_mul, norm_pow]
  calc
    _ ≤ ‖s‖^n := mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (norm_intCast_le_one K _)
    _ ≤ _ := hN n hn n hn' le_rfl
    _ ≤ _ := by
      rw [norm_mul, mul_comm ‖(n:K)‖]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h₃.le)
        (pow_nonneg (norm_nonneg _) _)

end Turns.Decay
