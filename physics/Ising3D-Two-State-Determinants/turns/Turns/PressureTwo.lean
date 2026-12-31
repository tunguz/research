import Turns.Pressure
import Ising.Shared.Theta.CharacteristicTwo.Final

/-!
# The reduced partition series through degree 18 modulo two

The characteristic-two identity in the Ising library writes the reduced
partition series as the fourth power of `modTwoJz`. Consequently only degrees
0 through 4 of `modTwoJz` matter. The coordinate change is the identity
through degree 4, and the two infinite products defining `modTwoJ` each
reduce to a product of four factors in the quotient by `X ^ 5`.
-/

noncomputable section

namespace Turns.Pressure

open Ising3D PowerSeries

private abbrev ModTwoSeries := PowerSeries (ZMod 2)

/-- The parameter change has no correction terms below degree five. -/
private theorem modTwoZ_congr : (X : ModTwoSeries) ^ 5 ∣ modTwoZ - X := by
  let P : ModTwoSeries := (expand 3 three_ne_zero modTwoEta * modTwoEta⁻¹) ^ 3
  have hP : X ∣ P - 1 := by
    rw [X_dvd_iff]
    simp [P, constantCoeff_expand, modTwoBridge_eta_constantCoeff]
  have h := pow_dvd_pow_of_dvd hP 4
  rw [← modTwoBridge_expand_four (P - 1), map_sub, map_one, modTwoBridge_expand_four] at h
  rw [modTwoZ, show (12 : ℕ) = 3 * 4 from rfl, pow_mul, ← mul_sub_one, pow_succ']
  exact mul_dvd_mul_left _ h

private theorem modTwoS_congr : (X : ModTwoSeries) ^ 5 ∣ X - modTwoS := by
  obtain ⟨-, hs, hzs, -⟩ := modTwo_S_spec
  have h := bulkModTwo_X_pow_dvd_subst 5 modTwoS modTwoZ X hs modTwoZ_congr
  rw [subst_X (HasSubst.of_constantCoeff_zero' hs)] at h
  unfold modTwoComp at hzs
  rwa [hzs] at h

section Projection
variable {R : Type*} [CommRing R] (f : ModTwoSeries →+* R)

private theorem map_congr_five (hf : f X ^ 5 = 0) {A B : ModTwoSeries} (h : X ^ 5 ∣ A - B) :
    f A = f B := by
  obtain ⟨r, hr⟩ := h
  apply eq_of_sub_eq_zero
  rw [← map_sub, hr, map_mul, map_pow, hf, zero_mul]

private theorem map_product_five (hf : f X ^ 5 = 0) (a : ℕ → ℕ) :
    f (thetaTowerProd a) =
      (1 + f X) ^ a 1 * (1 + f X ^ 2) ^ a 2 * (1 + f X ^ 3) ^ a 3 * (1 + f X ^ 4) ^ a 4 := by
  let _ : CharP ModTwoSeries 2 := bulkModTwo_charP
  rw [map_congr_five f hf (thetaTowerProd_X_pow_dvd a (show 4 ≤ 4 by decide))]
  simp [Finset.prod_range_succ, CharTwo.sub_eq_add]

private theorem map_product_cube (hf : f X ^ 5 = 0) (a : ℕ → ℕ) (ha : a 1 = 1) :
    f (expand 3 three_ne_zero (thetaTowerProd a)) = 1 + f X ^ 3 := by
  let _ : CharP ModTwoSeries 2 := bulkModTwo_charP
  have hh := thetaTowerProd_X_pow_dvd (R := ZMod 2) a (show 1 ≤ 1 by decide)
  simp [ha] at hh
  obtain ⟨r, hr⟩ := hh
  rw [eq_add_of_sub_eq hr, CharTwo.sub_eq_add]
  simp only [map_add, map_mul, map_pow, expand_X, map_one, ← pow_mul]
  rw [pow_eq_zero_of_le (by decide : 5 ≤ 3 * 2) hf, zero_mul, zero_add]

private theorem map_sq (j : ℕ) : (1 + f X ^ j) ^ 2 = 1 + f X ^ (j * 2) := by
  let _ : CharP ModTwoSeries 2 := bulkModTwo_charP
  rw [← map_pow, ← map_one f, ← map_add, ← map_pow, CharTwo.add_sq, one_pow, ← pow_mul,
    map_add, map_one, map_pow]

/-- Evaluate the product formula in any ring where the image of `X ^ 5` vanishes. -/
private theorem map_J (hf : f X ^ 5 = 0) :
    f modTwoJ = (1 + f X) * (1 + f X ^ 3) := by
  have h1 : (1 + f X) ^ 2 = 1 + f X ^ 2 := by simpa using map_sq f 1
  have h2 : (1 + f X) ^ 4 = 1 + f X ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h1, map_sq]
  have h3 : (1 + f X ^ 3) ^ 2 = 1 := by
    rw [map_sq, pow_eq_zero_of_le (by decide : 5 ≤ 3 * 2) hf, add_zero]
  have h8 : (1 + f X) ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, h2, map_sq,
      pow_eq_zero_of_le (by decide : 5 ≤ 4 * 2) hf, add_zero]
  have hD : f modTwoD = (1 + f X) * (1 + f X ^ 3) := by
    rw [modTwoD, map_product_five f hf, ← h1, ← h2, ← pow_mul, ← pow_mul]
    norm_num
    rw [h8, show (9 : ℕ) = 2 * 4 + 1 from rfl, pow_succ, pow_mul, h3,
      show (64 : ℕ) = 8 * 8 from rfl, pow_mul, h8]
    simp
  have hE : f modTwoEta ^ 6 = (1 + f X) ^ 2 := by
    rw [modTwoEta, map_product_five f hf, ← h1, ← h2]
    simp only [pow_one]
    calc
      _ = ((1 + f X) ^ 8) ^ 5 * (1 + f X) ^ 2 * ((1 + f X ^ 3) ^ 2) ^ 3 := by
        generalize (1 + f X) = u, (1 + f X ^ 3) = v
        ring
      _ = _ := by rw [h8, h3]; ring
  have hinv := congrArg f modTwoBridge_eta_mul_inv
  rw [map_mul, map_one] at hinv
  have hE3 : f (expand 3 three_ne_zero modTwoEta) = 1 + f X ^ 3 :=
    map_product_cube f hf (fun _ ↦ 1) rfl
  have hD3 : f (expand 3 three_ne_zero modTwoD) = 1 + f X ^ 3 :=
    map_product_cube f hf (fun n ↦ n ^ 2) rfl
  rw [modTwoJ, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    hE3, hD3, hD]
  calc
    _ = f (modTwoEta⁻¹) ^ 6 * (1 + f X) ^ 2 * ((1 + f X ^ 3) ^ 2) ^ 7 *
        ((1 + f X) * (1 + f X ^ 3)) := by
      generalize (1 + f X) = u, (1 + f X ^ 3) = v
      ring
    _ = _ := by rw [← hE, ← mul_pow, mul_comm _ (f modTwoEta), hinv, h3]; ring

end Projection

/-- Substitute the inverse parameter and project to the first five coefficients. -/
private theorem Jz_congr : (X : ModTwoSeries) ^ 5 ∣ modTwoJz - (1 + X + X ^ 3 + X ^ 4) := by
  let I : Ideal ModTwoSeries := Ideal.span {X ^ 5}
  let π := Ideal.Quotient.mk I
  have hπ : π X ^ 5 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have hS := modTwo_S_spec.2.1
  let ψ := π.comp (modTwoSubstHom modTwoS hS)
  have hψ : ψ X = π X := by
    simp only [ψ, RingHom.comp_apply, modTwoSubstHom_X]
    exact (map_congr_five π hπ modTwoS_congr).symm
  have h : ψ X ^ 5 = 0 := by rw [hψ, hπ]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change π _ = π _
  have hJ : π modTwoJz = ψ modTwoJ := by
    simp only [ψ, RingHom.comp_apply, modTwoSubstHom_apply, modTwoJz, modTwoComp]
  rw [hJ, map_J ψ h, hψ, map_add, map_add, map_add, map_one, map_pow, map_pow]
  ring

/-- In the bond variable, the odd coefficients of the integral exponential
through order 18 are exactly those in degrees 0, 4, 12 and 16. -/
theorem exp_mod_two (Λ : PowerSeries ℤ) (hΛ : constantCoeff Λ = 1)
    (he : (PowerSeries.exp ℚ).subst series = PowerSeries.map (Int.castRingHom ℚ) Λ)
    (n : ℕ) (hn : n ≤ 18) :
    (PowerSeries.coeff n Λ) % 2 = if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0 := by
  obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
  have hEq : Λ = expand 2 two_ne_zero E := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [← he, PowerSeries.map_expand, ← hE]
    exact (PowerSeries.expand_subst 2 two_ne_zero
      (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries) _).symm
  rw [hEq, constantCoeff_expand] at hΛ
  have hh := modTwo_bridge_z_unconditional E hΛ hE
  rw [← hEq, ← modTwoBridge_expand_four] at hh
  have hred := congrArg (PowerSeries.coeff n) hh
  rw [coeff_map, eq_intCast, coeff_expand] at hred
  have hsmall := (bulkModTwo_X_pow_dvd_sub_iff _ _ _).mp Jz_congr (n / 4) (by omega)
  rw [hsmall, map_add, map_add, map_add, coeff_X, coeff_one, coeff_X_pow, coeff_X_pow] at hred
  let b : ℤ := if n = 0 ∨ n = 4 ∨ n = 12 ∨ n = 16 then 1 else 0
  have hmod : (↑(PowerSeries.coeff n Λ) : ZMod 2) = (b : ZMod 2) := by
    rw [hred]
    unfold b
    interval_cases n <;> norm_num
  have hval : b % 2 = b := by unfold b; split <;> decide
  have hfinal := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hmod
  unfold Int.ModEq at hfinal
  rw [Nat.cast_ofNat, hval] at hfinal
  exact hfinal

end Turns.Pressure
