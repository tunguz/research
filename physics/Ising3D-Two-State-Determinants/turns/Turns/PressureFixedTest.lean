import Turns.PressureLowCubes
import Turns.PressureFixed
import Turns.PressureCubeResidue
import Turns.PressureGhostMod

/-!
# The degree-24 comparison on fixed edge sets

A congruence of the two cube polynomials modulo three controls the
logarithmic derivative modulo nine in half-degree twelve. Only the first
four coefficients of each fixed-set series are needed.
-/

namespace Turns.Pressure
open Ising3D Finset
private theorem fourth (P G : PowerSeries ℤ) (hp : PowerSeries.constantCoeff P = 1)
    (hg : G * P = PowerSeries.X * PowerSeries.derivative P) :
    let a := fun i ↦ PowerSeries.coeff i P
    PowerSeries.coeff 4 G =
      4 * a 4 - 4 * a 1 * a 3 - 2 * (a 2)^2 + 4 * (a 1)^2 * a 2 - (a 1)^4 := by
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
  norm_num [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, hp]
    at h0 h1 h2 h3 h4
  rw [h0] at h1 h2 h3 h4
  simp only [zero_mul, zero_add] at h1 h2 h3 h4
  rw [h1] at h2 h3 h4
  rw [eq_sub_of_add_eq' h2] at h3 h4
  rw [eq_sub_of_add_eq' h3] at h4
  rw [eq_sub_of_add_eq' h4]
  ring

/-- The number of rotation-invariant even subgraphs having `6j` edges. -/
noncomputable def fixedCount (m j : ℕ) : ℤ :=
  (((evenSubsets (bonds (box (fun _ ↦ m)))).filter
      (fun E ↦ E.image cycBond = E ∧ E.card = 6*j)).card : ℤ)

theorem coeff_fixedSeries (m j : ℕ) : PowerSeries.coeff j (fixedSeries m) = fixedCount m j := by
  simp only [fixedSeries, fixedCount, map_sum, PowerSeries.coeff_X_pow, sum_boole, filter_filter]
  apply congrArg (fun s : Finset (Finset Bond) ↦ (s.card : ℤ))
  refine filter_congr fun E hE ↦ ?_
  refine and_congr_right fun hc ↦ ?_
  have h := fixed_card (mem_evenSubsets.mp hE).2 hc
  omega

/-- Fourth Euler derivative coefficient in terms of the four fixed counts. -/
noncomputable def fixedFourth (m : ℕ) : ℤ :=
  let a := fixedCount m
  4 * a 4 - 4 * a 1 * a 3 - 2 * (a 2)^2 + 4 * (a 1)^2 * a 2 - (a 1)^4

theorem fixedFourth_mod (m : ℕ) :
    (9 : ℤ) ∣ boxLogScaled 12 (isoCount m m m) - 3 * fixedFourth m := by
  let P := (isoPoly (bonds (box (fun _ ↦ m))) : PowerSeries ℤ)
  have hp : PowerSeries.constantCoeff P = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_isoPoly]
  have h := ghostSeries_mod P (fixedSeries m) hp (fixed_one m) (fixed_congr m)
  have hf : PowerSeries.coeff 4 (ghostSeries (fixedSeries m)) = fixedFourth m := by
    rw [fourth _ _ (fixed_one m) (ghostSeries_mul _ (fixed_one m))]
    simp only [coeff_fixedSeries, fixedFourth]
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

/-- The only remaining test involves edge sets invariant under rotation.
Both ordinary low-degree cube terms were evaluated independently. -/
theorem z24_iff_fixed :
    z 24 % 3 = 0 ↔ (fixedFourth 5 - fixedFourth 4) % 3 = 2 := by
  rw [z24_iff_cubes]
  simp only [boxDifference, cube_four, cube_five]
  have h4 := fixedFourth_mod 4
  have h5 := fixedFourth_mod 5
  omega

/-- Sufficient finite data. The two count tables are explicit hypotheses. -/
theorem z24_of_fixed_counts
    (h4 : [fixedCount 4 1, fixedCount 4 2, fixedCount 4 3, fixedCount 4 4] =
      [3, 49, 351, 2501])
    (h5 : [fixedCount 5 1, fixedCount 5 2, fixedCount 5 3, fixedCount 5 4] =
      [4, 102, 924, 10554]) :
    z 24 % 3 = 0 := by
  rw [z24_iff_fixed]
  simp only [List.cons.injEq, and_true] at h4 h5
  obtain ⟨h41, h42, h43, h44⟩ := h4
  obtain ⟨h51, h52, h53, h54⟩ := h5
  norm_num [fixedFourth, h41, h42, h43, h44, h51, h52, h53, h54]

theorem exp_mod_three_of_fixed (hf : (fixedFourth 5 - fixedFourth 4) % 3 = 2)
    (n : ℕ) (hn : n ≤ 24) :
    PowerSeries.coeff n Euler.pressureUnit % 3 =
      if n = 0 ∨ n = 6 ∨ n = 12 then 1 else if n = 24 then 2 else 0 :=
  exp_mod_three_of_z24 (z24_iff_fixed.mpr hf) n hn

end Turns.Pressure
