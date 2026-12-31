import Turns.ReversalWalkDiff
import Turns.ReversalWalkDiv

/-!
# Vanishing derivatives of the ordinary and divided ternary rows

Differentiation at length eighteen supplies a factor nine. At length six
the differential already has a factor three, in addition to the factor
three from cubing. Cancelling the common integer three of the divided
row therefore leaves every first derivative divisible by three.
-/
noncomputable section
namespace Turns.Reversal

open MvPolynomial

theorem T_entry_dvd_three (i : Entry) (n : ℕ) : (3 : Generic) ∣ pderiv i
    (eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) (T (3*n))) := by
  apply dvd_trans _ (T_entry_dvd i _)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact dvd_mul_right _ _

theorem Differential.divided_dvd_three {σ : Type*} (i : σ) {a b u : MvPolynomial σ ℤ}
    (ha : (18 : MvPolynomial σ ℤ) ∣ pderiv i a) (hb : (6 : MvPolynomial σ ℤ) ∣ pderiv i b)
    (hu : a - b ^ 3 = 3 * u) : (3 : MvPolynomial σ ℤ) ∣ pderiv i u := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  have hd := congrArg (pderiv i) hu
  have hz : pderiv i (3 : MvPolynomial σ ℤ) = 0 := by
    simpa using (pderiv (R := ℤ) i).map_natCast 3
  rw [map_sub, pderiv_mul, hz, zero_mul, zero_add, pderiv_pow, hx, hy] at hd
  refine ⟨2 * (x - b ^ 2 * y), ?_⟩
  apply mul_left_cancel₀ (show (3 : MvPolynomial σ ℤ) ≠ 0 by norm_num)
  rw [← hd]
  norm_num
  ring

theorem U_entry_dvd_three (i : Entry) : (3 : Generic) ∣ pderiv i
    (eval₂ (Int.castRingHom Generic) (coords (gen 0) (gen 1) (gen 2)) U) := by
  have h := congrArg (eval₂Hom (Int.castRingHom Generic)
    (coords (gen 0) (gen 1) (gen 2))) U_eq
  rw [map_sub, map_pow, map_mul, map_ofNat] at h
  exact Differential.divided_dvd_three i (by simpa using T_entry_dvd i 18)
    (by simpa using T_entry_dvd i 6) h

end Turns.Reversal
