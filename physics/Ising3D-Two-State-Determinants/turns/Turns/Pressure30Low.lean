import Turns.PressureLowCubes
import Turns.PressureTransferSmall

/-!
# The degree-ten correction for the two cubes

Tight boxes occurring at half-degree five have total span at most five.
For every such span, the difference between its placement counts in
the two cubes is a linear combination of placement counts in boxes of
total side length at most eight. This reduces the required difference
to small packed transfers. The interpolation is checked on all spans.
-/

namespace Turns.Pressure.Degree30

open Ising3D Finset

private def rows : Finset (ℕ × ℕ × ℕ × ℤ) :=
  [(1, 1, 6, 36),
   (1, 2, 5, 40),
   (1, 3, 4, 42),
   (1, 4, 3, 42),
   (1, 5, 2, 40),
   (1, 6, 1, 36),
   (2, 1, 5, 40),
   (2, 2, 4, 43),
   (2, 3, 3, 44),
   (2, 4, 2, 43),
   (2, 5, 1, 40),
   (3, 1, 4, 42),
   (3, 2, 3, 44),
   (3, 3, 2, 44),
   (3, 4, 1, 42),
   (4, 1, 3, 42),
   (4, 2, 2, 43),
   (4, 3, 1, 42),
   (5, 1, 2, 40),
   (5, 2, 1, 40),
   (6, 1, 1, 36),
   (1, 1, 5, -185),
   (1, 2, 4, -200),
   (1, 3, 3, -205),
   (1, 4, 2, -200),
   (1, 5, 1, -185),
   (2, 1, 4, -200),
   (2, 2, 3, -210),
   (2, 3, 2, -210),
   (2, 4, 1, -200),
   (3, 1, 3, -205),
   (3, 2, 2, -210),
   (3, 3, 1, -205),
   (4, 1, 2, -200),
   (4, 2, 1, -200),
   (5, 1, 1, -185),
   (1, 1, 4, 376),
   (1, 2, 3, 396),
   (1, 3, 2, 396),
   (1, 4, 1, 376),
   (2, 1, 3, 396),
   (2, 2, 2, 406),
   (2, 3, 1, 396),
   (3, 1, 2, 396),
   (3, 2, 1, 396),
   (4, 1, 1, 376),
   (1, 1, 3, -378),
   (1, 2, 2, -388),
   (1, 3, 1, -378),
   (2, 1, 2, -388),
   (2, 2, 1, -388),
   (3, 1, 1, -378),
   (1, 1, 2, 188),
   (1, 2, 1, 188),
   (2, 1, 1, 188),
   (1, 1, 1, -37)].toFinset

private def place (i j k x y z : ℕ) : ℤ :=
  ((x-i : ℕ) : ℤ) * ((y-j : ℕ) : ℤ) * ((z-k : ℕ) : ℤ)

private theorem interpolate : ∀ i j k : Fin 6, i.val + j.val + k.val ≤ 5 →
    place i j k 6 6 6 - place i j k 5 5 5 =
      ∑ r ∈ rows, r.2.2.2 * place i j k r.1 r.2.1 r.2.2.1 := by
  decide +kernel

private theorem log_interp (m : Fin 3 →₀ ℕ) (hm : m.degree = 5) :
    MvPowerSeries.coeff m (logSeries (bonds (box ![6,6,6]))) -
    MvPowerSeries.coeff m (logSeries (bonds (box ![5,5,5]))) =
      ∑ r ∈ rows, (r.2.2.2 : ℚ) *
        MvPowerSeries.coeff m (logSeries (bonds (box ![r.1,r.2.1,r.2.2.1]))) := by
  obtain ⟨s, w, hb, hs⟩ := coeff_logSeries_box_tight m
  simp_rw [hs]
  rw [← sum_sub_distrib]
  simp only [Finset.mul_sum]
  rw [sum_comm (s := rows)]
  refine sum_congr rfl fun e he ↦ ?_
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm
  have h0 := hb e he 0
  have h1 := hb e he 1
  have h2 := hb e he 2
  have hh := interpolate ⟨e 0, by omega⟩ ⟨e 1, by omega⟩ ⟨e 2, by omega⟩ (by simp; omega)
  have hq := congrArg (fun v : ℤ ↦ (v : ℚ)) hh
  simp only [place, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hq
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ← mul_sub]
  erw [hq, Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  exact mul_left_comm _ _ _

private theorem scaled_rename (x y z : ℕ) :
    (boxLogScaled 5 (isoCount x y z) : ℚ) = 5 *
      PowerSeries.coeff 5 (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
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

private theorem low_interp :
    boxLogScaled 5 (isoCount 6 6 6) - boxLogScaled 5 (isoCount 5 5 5) =
      ∑ r ∈ rows, r.2.2.2 * boxLogScaled 5 (isoCount r.1 r.2.1 r.2.2.1) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, scaled_rename]
  simp only [PowerSeries.coeff_def (s := Finsupp.single () 5) (n := 5) (by simp),
    MvPowerSeries.coeff_rename, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [sum_comm (s := rows)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hm
  have hdeg : m.degree = 5 := by
    rw [← Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()), hm, Finsupp.degree_single]
  rw [← mul_sub, log_interp m hdeg, Finset.mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

theorem low_cubes :
    boxLogScaled 5 (isoCount 6 6 6) - boxLogScaled 5 (isoCount 5 5 5) = 420900 := by
  rw [low_interp]
  simp only [← sortedCount_eq]
  simp only [sortedCount, ← smallLog_eq]
  decide +kernel

end Turns.Pressure.Degree30
