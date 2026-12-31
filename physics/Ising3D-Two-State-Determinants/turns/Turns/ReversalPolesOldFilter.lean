import Turns.ReversalPolesOldPacket
import Turns.ReversalPolesOldSlope
import Turns.ReversalProjectionProjectHighRows
import Turns.ReversalStraightSubstitute

/-! # Extraction of a regular Laurent coefficient in the weighted series

A radial coefficient in degree j displaces the inner Laurent exponent
by 2(d − j). The observed exponent thus selects precisely j = d − n.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset PowerSeries
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K]

private theorem shift_x (K : Type*) [NormedField K] (d j : ℕ) :
    ((x K)^((d:ℤ)-j)).val = HahnSeries.single (2*((d:ℤ)-j)) 1 := by
  rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, x_val, x_inv_val,
    HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.single_mul_single,
    one_pow, one_pow, mul_one]
  rw [nsmul_eq_mul, nsmul_eq_mul]
  rw [show (d:ℤ)*2 + (j:ℤ)*(-2) = 2*((d:ℤ)-j) by ring, sub_eq_add_neg]

private theorem above_cut {d n k : ℕ} {f : K[T;T⁻¹]}
    (h : Infinity.Jet.Cut (↑(d+k:ℕ)) f) (hn : d < n) :
    coeff (n+k) (Decay.expand (Infinity.regular f)) = 0 := by
  rw [Infinity.regular, Decay.expand_toLaurent, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have h₁ : (1-Polynomial.X : Polynomial K).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul h.trunc h₁)).trans_lt (by simpa using Nat.add_lt_add_right hn k)

private theorem norm_high {d n k : ℕ} {f : K[T;T⁻¹]}
    (h : Infinity.Jet.Cut (↑(d+k:ℕ)) f) (hn : n ≤ d) :
    coeff (d-n) (C (((x K)⁻¹).val ^ k) *
      Infinity.Jet.Transform.lift (scal K) (x K) (d+k) f) =
    scal K (coeff (n+k) (Decay.expand (Infinity.regular f))) *
      ((x K)^((d:ℤ)-(d-n:ℕ))).val := by
  have hs := Infinity.Jet.Transform.lift_high (scal K) (x K) f h (Nat.add_le_add_right hn k)
  rw [show d+k-(n+k) = d-n by omega] at hs
  rw [show (d:ℤ)-(d-n:ℕ) = (n:ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val,
    coeff_C_mul, hs, pow_add, ← mul_assoc _ ((x K).val ^ n), mul_left_comm, ← mul_pow,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, mul_one]

private theorem outside_radial (b : Exp) (j : ℕ) (h : b 5 < j) (a : K)
    (p : MvPolynomial (Fin 6) K) :
    Infinity.Substitute.coeffAt (MvPolynomial.X 5^j * MvPolynomial.C a * p) b = 0 := by
  have he := polymap_coeff (MvPolynomial.X 5^j * MvPolynomial.C a * p) b (pick 0 b 0 0)
  rw [ite_eq_left rfl, map_mul, map_mul, map_pow, polymap_last, peek, mul_assoc,
    coeff_X_pow_mul', ite_eq_right (not_le.mpr h)] at he
  simpa using he.symm

private theorem packet_read (b : Exp) (d n j : ℕ) (hj : j ≤ b 5) (a : K)
    (p : MvPolynomial (Fin 6) K) :
    ((((scal K a * ((x K)^((d:ℤ)-j)).val *
      coeff (b 5-j) (polymap K p)).coeff (pick n b 0 0)).coeff 0).coeff (cutIndex b)) =
    if n+j = d then Infinity.Substitute.coeffAt (MvPolynomial.X 5^j * MvPolynomial.C a * p) b
    else 0 := by
  have he := polymap_coeff (MvPolynomial.X 5^j * MvPolynomial.C a * p) b
    (pick n b 0 0 - 2*((d:ℤ)-j))
  rw [map_mul, map_mul, map_pow, polymap_last, peek, polymap_C, mul_assoc,
    coeff_X_pow_mul', ite_eq_left hj, coeff_C_mul] at he
  rw [mul_right_comm, shift_x, HahnSeries.coeff_mul_single, mul_one, he]
  have hs : pick n b 0 0 - 2*((d:ℤ)-j) = pick 0 b 0 0 ↔ n+j = d := by
    simp only [pick, Prod.fst_zero, Prod.snd_zero]
    omega
  simp only [hs]

/-- Extract a coefficient of the transformed regular part, with arbitrary clearing power. -/
theorem old_filter (b : Exp) (n k d : ℕ) (p : MvPolynomial (Fin 6) K) (f : K[T;T⁻¹])
    (h : Infinity.Jet.Cut (↑(d+k:ℕ)) f) :
    peek (polymap K p * (C (((x K)⁻¹).val ^ k) *
        Infinity.Jet.Transform.lift (scal K) (x K) (d+k) f)) (b 5) (pick n b 0 0) 0 b =
      Infinity.Substitute.coeffAt (MvPolynomial.X 5^(d-n) *
        MvPolynomial.C (coeff (n+k) (Decay.expand (Infinity.regular f))) * p) b := by
  rw [mul_comm (polymap K p), peek, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', MvPolynomial.coeff_sum]
  by_cases hn : n ≤ d
  · by_cases hb : d-n ≤ b 5
    · rw [sum_eq_single_of_mem (d-n) (mem_range.mpr (by omega))]
      · rw [norm_high h hn, packet_read b d n _ hb, ite_eq_left (by omega)]
      · intro j hj hne
        rw [mem_range] at hj
        obtain ⟨a,ha⟩ := norm_slope d k j f h
        rw [ha, packet_read b d n j (by omega), ite_eq_right (by omega)]
    · rw [outside_radial b (d-n) (by omega)]
      refine sum_eq_zero fun j hj => ?_
      rw [mem_range] at hj
      obtain ⟨a,ha⟩ := norm_slope d k j f h
      rw [ha, packet_read b d n j (by omega), ite_eq_right (by omega)]
  · rw [above_cut h (by omega : d < n), map_zero, mul_zero, zero_mul,
      Infinity.Substitute.coeffAt, AddMonoidAlgebra.coeff_zero]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    obtain ⟨a,ha⟩ := norm_slope d k j f h
    rw [ha, packet_read b d n j (by omega), ite_eq_right (by omega)]

end Turns.Reversal.Straight.Flux
