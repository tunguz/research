import Turns.Pressure30Shell
import Turns.Pressure30Low
import Turns.Pressure30Fixed
import Turns.PressureGhostMod

/-!
# The normalized logarithmic derivative at degree thirty

Each cube's degree-thirty term modulo nine is controlled by its cyclically
fixed subgraphs through the fifth quotient coefficient. The ordinary
degree-ten correction uses the difference of the two cube logarithms.
-/

namespace Turns.Pressure
namespace Degree30

open Ising3D Finset

private theorem fifth (P G : PowerSeries ℤ) (hp : PowerSeries.constantCoeff P = 1)
    (hg : G * P = PowerSeries.X * PowerSeries.derivative P) :
    let a := fun i ↦ PowerSeries.coeff i P
    PowerSeries.coeff 5 G =
      5 * a 5 - 5 * a 1 * a 4 - 5 * a 2 * a 3 + 5 * (a 1)^2 * a 3 +
      5 * a 1 * (a 2)^2 - 5 * (a 1)^3 * a 2 + (a 1)^5 := by
  have recu (n : ℕ) :
      (∑ j ∈ range (n+1), PowerSeries.coeff j G * PowerSeries.coeff (n-j) P) =
        (n : ℤ) * PowerSeries.coeff n P := by
    rw [← coeff_X_mul_derivative, ← hg, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i G * PowerSeries.coeff j P)]
  have h0 := recu 0
  have h1 := recu 1
  have h2 := recu 2
  have h3 := recu 3
  have h4 := recu 4
  have h5 := recu 5
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hp]
    at h0 h1 h2 h3 h4 h5
  rw [h0] at h1 h2 h3 h4 h5
  simp only [zero_mul, zero_add] at h1 h2 h3 h4 h5
  rw [h1] at h2 h3 h4 h5
  rw [eq_sub_of_add_eq' h2] at h3 h4 h5
  rw [eq_sub_of_add_eq' h3] at h4 h5
  rw [eq_sub_of_add_eq' h4] at h5
  rw [eq_sub_of_add_eq' h5]
  ring

/-- Fifth Euler derivative coefficient in terms of the five fixed counts. -/
noncomputable def fixedFifth (m : ℕ) : ℤ :=
  let a := fixedCount m
  5 * a 5 - 5 * a 1 * a 4 - 5 * a 2 * a 3 + 5 * (a 1)^2 * a 3 +
      5 * a 1 * (a 2)^2 - 5 * (a 1)^3 * a 2 + (a 1)^5

theorem fixedFifth_mod (m : ℕ) :
    (9 : ℤ) ∣ boxLogScaled 15 (isoCount m m m) - 3 * fixedFifth m := by
  let P := (isoPoly (bonds (box (fun _ ↦ m))) : PowerSeries ℤ)
  have hp : PowerSeries.constantCoeff P = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_isoPoly]
  have h := ghostSeries_mod_expand P (fixedSeries m) hp (fixed_one m) 3 three_ne_zero (fixed_congr m) 5
  have hf : PowerSeries.coeff 5 (ghostSeries (fixedSeries m)) = fixedFifth m := by
    rw [fifth _ _ (fixed_one m) (ghostSeries_mul _ (fixed_one m))]
    simp only [coeff_fixedSeries, fixedFifth]
  have hg : ghostSeries P = PowerSeries.mk (fun j ↦ boxLogScaled j (isoCount m m m)) := by
    have hu : P ≠ 0 := by
      intro he
      rw [he, map_zero] at hp
      contradiction
    apply mul_right_cancel₀ hu
    rw [ghostSeries_mul _ hp]
    have he : ![m, m, m] = (fun _ : Fin 3 ↦ m) := by funext i; fin_cases i <;> rfl
    have hh := box_ghost_series m m m
    rw [he] at hh
    exact hh.symm
  rwa [hf, hg, PowerSeries.coeff_mk] at h

theorem fifth_difference : (fixedFifth 6 - fixedFifth 5) % 3 = 2 := by
  have h5 := fixed_five
  have h6 := fixed_six
  simp only [List.cons.injEq, and_true] at h5 h6
  obtain ⟨h51, h52, h53, h54, h55⟩ := h5
  obtain ⟨h61, h62, h63, h64, h65⟩ := h6
  norm_num [fixedFifth, h51, h52, h53, h54, h55, h61, h62, h63, h64, h65]

end Degree30

open Degree30 in
/-- The extra residue required beyond the tables through degree 28. -/
theorem z_thirty : z 30 % 3 = 0 := by
  rw [z30_iff_cubes]
  simp only [Degree30.boxDifference]
  have h5 := fixedFifth_mod 5
  have h6 := fixedFifth_mod 6
  have hg := fifth_difference
  have hl := low_cubes
  omega

end Turns.Pressure
