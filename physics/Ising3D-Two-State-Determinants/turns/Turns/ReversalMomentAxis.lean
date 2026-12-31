import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The one-axis and two-axis factors in the third pole

The integer quotient comes before the residue map. For a multiple j of
three, its residue agrees with that of the *next* central coefficient.
This avoids dividing by j in the residue field, for any ramification index.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries

/-- Coefficient cⱼ/j of the single-axis pole. We use the index n = j − 1. -/
def cat (n : ℕ) : ℕ := Nat.centralBinom n / (n+1)

theorem cat_mul (n : ℕ) : (n+1) * cat n = Nat.centralBinom n :=
  Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)

/-- A division-free recurrence valid before reduction. -/
theorem central_next (n : ℕ) :
    Nat.centralBinom (n+1) = 2 * (2*n+1) * cat n := by
  apply Nat.mul_left_cancel (show 0 < n + 1 by omega)
  rw [Nat.succ_mul_centralBinom_succ, ← cat_mul n]
  ring

variable {R : Type*} [CommRing R] [CharP R 3]

private theorem cast_of_modEq {u v : ℕ} (h : u ≡ v [MOD 3]) :
    (u : R) = (v : R) := by
  have hc := congrArg (ZMod.castHom (dvd_refl 3) R) ((ZMod.natCast_eq_natCast_iff u v 3).mpr h)
  simpa only [map_natCast] using hc

private theorem three_zero (R : Type*) [CommRing R] [CharP R 3] : (3:R) = 0 := by
  simpa using (CharP.cast_eq_zero R 3)

theorem central_mul_three_pow (n t : ℕ) :
    (Nat.centralBinom (n * 3^t) : R) = (Nat.centralBinom n : R) := by
  apply cast_of_modEq
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (n * 3^t) = 3^t * (2*n) by ring, mul_comm n]
  exact Choose.choose_pow_mul_pow_mul_modEq_choose_nat

theorem central_mul_three (n : ℕ) :
    (Nat.centralBinom (3*n) : R) = (Nat.centralBinom n : R) := by
  simpa only [pow_one, mul_comm n 3] using central_mul_three_pow (R := R) n 1

theorem central_one (n : ℕ) :
    (Nat.centralBinom (3*n+1) : R) = 2 * (Nat.centralBinom n : R) := by
  rw [← Nat.cast_ofNat (R := R) (n := 2), ← Nat.cast_mul]
  apply cast_of_modEq
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [show 2 * (3*n+1) % 3 = 2 by omega, show (3*n+1)%3 = 1 by omega,
    show 2 * (3*n+1) / 3 = 2*n by omega, show (3*n+1)/3 = n by omega]
  exact Nat.ModEq.refl _

theorem central_two (n : ℕ) : (Nat.centralBinom (3*n+2) : R) = 0 := by
  rw [← Nat.cast_zero (R := R)]
  apply cast_of_modEq
  rw [Nat.centralBinom_eq_two_mul_choose]
  refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  rw [show 2 * (3*n+2) % 3 = 1 by omega, show (3*n+2)%3 = 2 by omega,
    show Nat.choose 1 2 = 0 by decide, zero_mul]

theorem central_divisible {j : ℕ} (hj : 0 < j) (hd : 3 ∣ j) :
    (Nat.centralBinom (j-1) : R) = 0 := by
  obtain ⟨n,rfl⟩ := hd
  rw [show 3*n - 1 = 3*(n-1)+2 by omega]
  exact central_two _

theorem cat_divisible {j : ℕ} (hj : 0 < j) (hd : 3 ∣ j) :
    (cat (j-1) : R) = (Nat.centralBinom j : R) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hn : (n : R) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff R 3]
    exact hd
  rw [Nat.succ_sub_one, central_next, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have he : 2 * (2 * (n : R) + 1) = 1 := by
    linear_combination 4 * hn - three_zero R
  rw [he, one_mul]

theorem upper_central {t l : ℕ} (ht : 0 < t) (hl : 0 < l) :
    (Nat.centralBinom (l * 3^t - 1) : R) = 0 :=
  central_divisible (by positivity) (dvd_mul_of_dvd_right (dvd_pow_self _ ht.ne') _)

theorem upper_cat {t l : ℕ} (ht : 0 < t) (hl : l = 1 ∨ l = 2 ∨ l = 5) :
    (cat (l * 3^t - 1) : R) = if l = 1 then 2 else 0 := by
  have hp : 0 < l := by omega
  rw [cat_divisible (by positivity) (dvd_mul_of_dvd_right (dvd_pow_self _ ht.ne') _),
    central_mul_three_pow]
  rcases hl with rfl | rfl | rfl
  · rw [show Nat.centralBinom 1 = 2 by decide, Nat.cast_ofNat, ite_eq_left rfl]
  · rw [ite_eq_right (by decide : 2 ≠ 1)]
    exact central_two 0
  · rw [ite_eq_right (by decide : 5 ≠ 1)]
    exact central_two 1

/-- The integer coefficient cⱼ²/j. -/
def pairNum (n : ℕ) : ℕ := Nat.centralBinom n * cat n

theorem pair_zero (n : ℕ) :
    (pairNum (3*n) : R) = (Nat.centralBinom n : R)^2 := by
  have h := congrArg (Nat.cast : ℕ → R) (cat_mul (3*n))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, three_zero,
    zero_mul, zero_add, one_mul, central_mul_three] at h
  rw [pairNum, Nat.cast_mul, central_mul_three, h, sq]

theorem pair_one (n : ℕ) :
    (pairNum (3*n+1) : R) = - (Nat.centralBinom n : R)^2 := by
  have h := congrArg (Nat.cast : ℕ → R) (cat_mul (3*n+1))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, three_zero,
    zero_mul, zero_add, one_add_one_eq_two, central_one] at h
  rw [pairNum, Nat.cast_mul, central_one]
  linear_combination (Nat.centralBinom n : R) * h + (Nat.centralBinom n : R)^2 * three_zero R

theorem pair_two (n : ℕ) : (pairNum (3*n+2) : R) = 0 := by
  rw [pairNum, Nat.cast_mul, central_two, zero_mul]

/-- The auxiliary series Φ. Its coefficients are squares in the prime field. -/
def phi (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk (fun n => ((Nat.centralBinom n : R)^2))

/-- The series from the two active axes, with its initial factor T removed. -/
def pairTail (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n => (pairNum n : R)

omit [CharP R 3] in
private theorem shift_zero (f : R⟦X⟧) (n : ℕ) :
    coeff (3*n) (X * expand 3 (by decide) f) = 0 := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
  split
  · exact coeff_expand_of_not_dvd _ _ _ (by omega)
  · rfl

omit [CharP R 3] in
private theorem shift_one (f : R⟦X⟧) (n : ℕ) :
    coeff (3*n+1) (X * expand 3 (by decide) f) = coeff n f := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul, coeff_expand_mul]

omit [CharP R 3] in
private theorem shift_two (f : R⟦X⟧) (n : ℕ) :
    coeff (3*n+2) (X * expand 3 (by decide) f) = 0 := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul', ite_eq_left (by omega)]
  exact coeff_expand_of_not_dvd _ _ _ (by omega)

private theorem split_nat (n : ℕ) : ∃ m, n = 3*m ∨ n = 3*m+1 ∨ n = 3*m+2 :=
  ⟨n / 3, by omega⟩

private theorem phi_frob : expand 3 (by decide) (phi R) = (phi R)^3 := by
  have h : PowerSeries.map (frobenius R 3) (phi R) = phi R := by
    ext n
    rw [coeff_map, phi, coeff_mk, map_pow, map_natCast]
  rw [← map_frobenius_expand 3 (by decide), map_expand, h]

theorem phi_rec : phi R = (1+X) * (phi R)^3 := by
  rw [← phi_frob, add_mul, one_mul]
  ext n
  obtain ⟨m,rfl | rfl | rfl⟩ := split_nat n
  · rw [map_add, coeff_expand_mul, shift_zero, add_zero, phi, coeff_mk,
      coeff_mk, central_mul_three]
  · rw [map_add, coeff_expand_of_not_dvd 3 _ _ (by omega), shift_one, zero_add,
      phi, coeff_mk, coeff_mk, central_one]
    linear_combination (Nat.centralBinom m : R)^2 * three_zero R
  · rw [map_add, coeff_expand_of_not_dvd 3 _ _ (by omega), shift_two, add_zero,
      phi, coeff_mk, central_two, zero_pow (by decide : 2 ≠ 0)]

theorem pairTail_eq : pairTail R = (1-X) * (phi R)^3 := by
  rw [← phi_frob, sub_mul, one_mul]
  ext n
  obtain ⟨m,rfl | rfl | rfl⟩ := split_nat n
  · rw [map_sub, coeff_expand_mul, shift_zero, sub_zero, pairTail, coeff_mk,
      pair_zero, phi, coeff_mk]
  · rw [map_sub, coeff_expand_of_not_dvd 3 _ _ (by omega), shift_one, zero_sub,
      pairTail, coeff_mk, pair_one, phi, coeff_mk]
  · rw [map_sub, coeff_expand_of_not_dvd 3 _ _ (by omega), shift_two, sub_zero,
      pairTail, coeff_mk, pair_two]

theorem phi_constant (R : Type*) [CommRing R] : constantCoeff (phi R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, phi, coeff_mk, Nat.centralBinom_zero,
    Nat.cast_one, one_pow]

theorem phi_inverse_sqrt : (1+X) * (phi R)^2 = 1 := by
  have hu : IsUnit (phi R) := isUnit_iff_constantCoeff.mpr (by rw [phi_constant]; exact isUnit_one)
  apply hu.mul_right_cancel
  rw [mul_assoc, ← pow_succ, one_mul]
  exact phi_rec.symm

/-- The pair summation after removing the common denominator. D is the
unit 1+Cz², W its inverse, V = bz + ωz². The result includes the existence
of the normalized inverse square root G over arbitrary coefficient rings. -/
theorem pair_substitution (D W V : R⟦X⟧) (hD : constantCoeff D = 1)
    (hW : D * W = 1) (hV : constantCoeff V = 0) :
    ∃ G : R⟦X⟧, constantCoeff G = 1 ∧ (D^2+V^2) * G^2 = 1 ∧
      D * ((X * pairTail R).subst ((V*W)^2)) = V^2 * (D^2-V^2) * G^3 := by
  let T := (V*W)^2
  have hT : constantCoeff T = 0 := by
    simp [T, hV]
  have hw : constantCoeff W = 1 := by
    simpa only [map_mul, map_one, hD, one_mul] using congrArg constantCoeff hW
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hT
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := PowerSeries.substAlgHom hs
  have hco : ⇑σ = subst (R := R) T := PowerSeries.coe_substAlgHom hs
  have hX : σ X = T := PowerSeries.substAlgHom_X hs
  have hφ : constantCoeff (σ (phi R)) = 1 := by
    rw [hco, constantCoeff_eq]
    rw [constantCoeff_subst_of_constantCoeff_zero hT, phi_constant, map_one]
  have hi := congrArg σ (phi_inverse_sqrt (R := R))
  rw [map_mul, map_add, map_one, hX, map_pow] at hi
  have he : (D^2 + V^2) * W^2 = 1 + T := by
    rw [add_mul, ← mul_pow, hW, one_pow, ← mul_pow]
  refine ⟨W * σ (phi R), by rw [map_mul, hw, hφ, one_mul], ?_, ?_⟩
  · rw [mul_pow, ← mul_assoc, he, hi]
  · rw [← hco]
    rw [pairTail_eq, map_mul, map_mul, map_pow, map_sub, map_one, hX]
    have hn : (D^2 - V^2) * W^2 = 1 - T := by
      rw [sub_mul, ← mul_pow, hW, one_pow, ← mul_pow]
    rw [← hn]
    dsimp [T]
    calc
      _ = (D*W) * (V^2 * (D^2-V^2) * (W * σ (phi R))^3) := by ring
      _ = _ := by rw [hW, one_mul]

end Turns.ReversalMoment
