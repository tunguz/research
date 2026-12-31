import Turns.PressureTransferModel
import Turns.PressurePackedLog
import Ising.Shared.Lattice.Clusters.TightBox
import Ising.Shared.Analysis.PowerSeries.LogCoeffPowers

/-!
# The fourth logarithmic coefficient of the side-five cube

A nonempty even edge set cannot use only one axis. Thus a term of
half-degree four in the logarithm has span at most three along every
axis. Its number of placements is affine in each side from length three
onwards, so boxes of sides three and four suffice.
-/

namespace Turns.Pressure
open Ising3D

private theorem log_pure_zero (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (hp : ∀ i, i ≠ 0 → m i = 0) : MvPowerSeries.coeff m (logSeries G) = 0 := by
  have ht : truncHalfPoly G m = 0 := by
    ext k
    rw [coeff_truncHalfPoly, AddMonoidAlgebra.coeff_zero]
    split_ifs with h
    · have hk : ∀ i, i ≠ 0 → k i = 0 :=
        fun i hi ↦ Nat.eq_zero_of_le_zero ((h.2 i).trans_eq (hp i hi))
      rw [filter_halfMonomial_eq_empty G 0 hk h.1, Finset.card_empty]
      rfl
    · rfl
  rw [coeff_logSeries_eq_sum_pow]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [coeff_halfSeries_sub_one_pow_eq, ht, zero_pow (Nat.succ_ne_zero r)]
  simp

private theorem log_affine (m : Fin 3 →₀ ℕ) (hm : m.degree = 4) (y z : ℕ) :
    MvPowerSeries.coeff m (logSeries (bonds (box ![5, y, z]))) =
      2 * MvPowerSeries.coeff m (logSeries (bonds (box ![4, y, z]))) -
        MvPowerSeries.coeff m (logSeries (bonds (box ![3, y, z]))) := by
  by_cases hx : m 0 ≤ 3
  · obtain ⟨s, w, hb, hs⟩ := coeff_logSeries_box_tight m
    rw [hs, hs, hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have h : e 0 ≤ 3 := (hb e he 0).trans hx
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Nat.cast_sub h, Nat.cast_sub (show e 0 ≤ 4 by omega),
      Nat.cast_sub (show e 0 ≤ 5 by omega)]
    push_cast
    ring
  · have hp : ∀ i, i ≠ 0 → m i = 0 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm
      intro i hi
      fin_cases i <;> simp_all <;> omega
    rw [log_pure_zero _ m hp, log_pure_zero _ m hp, log_pure_zero _ m hp]
    ring

private theorem scaled_rename (x y z : ℕ) :
    (boxLogScaled 4 (isoCount x y z) : ℚ) = 4 *
      PowerSeries.coeff 4 (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
        (logSeries (bonds (box ![x, y, z]))) : PowerSeries ℚ) := by
  let m := ![x, y, z]
  have hu : cubAG_Au m = (((isoPoly (bonds (box m))).map (Int.castRingHom ℚ)) :
      PowerSeries ℚ) := by
    ext i
    rw [cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_map]
    split_ifs with h
    · rw [h, coeff_zero_isoPoly, map_one]
    · exact cubAG_A_eq_coeff_isoPoly m i
  rw [boxLogScaled_eq _ _ m (isoCount_eq x y z), cubAG_coeff_logP_two_mul, hu, rename_logSeries]
  norm_num [m]

/-- A unit increase from four to five sites adds as much as the preceding step. -/
theorem box_four_affine (y z : ℕ) :
    boxLogScaled 4 (isoCount 5 y z) =
      2 * boxLogScaled 4 (isoCount 4 y z) - boxLogScaled 4 (isoCount 3 y z) := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sub, Int.cast_mul, scaled_rename, scaled_rename, scaled_rename]
  norm_num
  simp only [PowerSeries.coeff_def (s := Finsupp.single () 4) (n := 4) (by simp),
    MvPowerSeries.coeff_rename, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm
  have hdeg : m.degree = 4 := by
    rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hm, Finsupp.degree_single]
  rw [log_affine m hdeg]
  ring

theorem cube_four : boxLogScaled 4 (isoCount 4 4 4) = 12768 := by
  rw [packed_log 4 4 4 4 21 (by decide +kernel)]
  decide +kernel

private theorem low443 : boxLogScaled 4 (isoCount 4 4 3) = 7666 := by
  rw [packed_log 4 4 3 4 19 (by decide +kernel)]
  decide +kernel

private theorem low433 : boxLogScaled 4 (isoCount 4 3 3) = 4544 := by
  rw [packed_log 4 3 3 4 17 (by decide +kernel)]
  decide +kernel

private theorem low333 : boxLogScaled 4 (isoCount 3 3 3) = 2652 := by
  rw [packed_log 3 3 3 4 15 (by decide +kernel)]
  decide +kernel


/-- Extrapolate along the three axes using only the four sorted box shapes
above. The largest cross-section checked is the one for the side-four cube. -/
theorem cube_five : boxLogScaled 4 (isoCount 5 5 5) = 34764 := by
  have a := box_four_affine 5 5
  have b := box_four_affine 5 4
  have c := box_four_affine 5 3
  have d := box_four_affine 4 4
  have e := box_four_affine 4 3
  have f := box_four_affine 3 3
  simp only [← sortedCount_eq] at a b c d e f
  norm_num [sortedCount, max_def, min_def] at a b c d e f
  rw [cube_four, low443] at d
  rw [low443, low433] at e
  rw [low433, low333] at f
  omega

end Turns.Pressure
