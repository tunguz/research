import Turns.ReversalProjectionMomentsChange

/-! # The constant slice at the origin vanishes before and after Laurent shifts -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries Input.Formula RepeatDegree Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R] (M B ρ ℓ p E q : R)

theorem origin_piece (m : ℕ) (hm : m ≤ 3) :
    piece M B ρ ℓ p E q m 0 0 0 = 0 := by
  by_cases h : m = 0
  · subst m
    have hb := graded_base _ _ _ (at_base M B ρ ℓ p E q)
    have hc : constantCoeff (leading (C M) (C B)) = 1 := by
      rw [← hb, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        graded_constant, map_one]
    have hl : PowerSeries.map (Scale.collapse R) (leading (C M) (C B)) = 1 := by
      simp [leading,star,axisFactor,diag,V,Scale.collapse_single]
    rw [piece,projected,coeff_zero_eq_constantCoeff_apply (transpose _ (logOf _)),transpose_constant,
      ← log_map _ _ (graded_constant _), hb]
    ext1 y
    rw [coeff_transpose, output, coeff_mk, map_zero]
    change coeff 0 (coeff 0 (active (omegaSeries R⟦X⟧) (xi R⟦X⟧) _ 0)) = _
    simp only [coeff_zero_eq_constantCoeff_apply]
    refine (Scale.inactive _).trans ?_
    rw [← coeff_map, ← log_map _ _ hc, hl, logOf_eq, sub_self,
      subst_zero_of_constantCoeff_zero constantCoeff_log, map_zero]
  · rw [piece, projected_active_zero _ _ _ _ hm (by omega), map_zero, map_zero]

theorem origin_cleared (m : ℕ) (hm : m ≤ 3) :
    cleared M B ρ ℓ p E q 0 m = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [index_iff] at hi
  rw [show i.1.2 = 0 by omega, show i.1.1 = 0 by omega, show i.2 = 0 by omega,
    origin_piece _ _ _ _ _ _ _ m hm, mul_zero]

theorem nonnegative_zero (m : ℕ) (hm : m ≤ 3) :
    nonnegative M B ρ ℓ p E q 0 m = 0 := by
  ext1 y
  rw [nonnegative, Decay.PoleGroup.coeff_tail,origin_cleared _ _ _ _ _ _ _ m hm,
    map_zero,map_zero]

theorem full_zero : full M B ρ ℓ p E q 0 = 0 := by
  simp [full_formula,Projection.total,nonnegative_zero]

end Turns.Reversal.ProjectionMoments.Pole.Explicit
