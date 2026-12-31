import Turns.ReversalNecessaryLocal
import Turns.ReversalReduction

/-!
# Necessary conditions on the specific matching blocks

No simultaneous conjugation or replacement of the blocks occurs in
the surviving case. Each normalization multiplies all three matrices
by one scalar. Therefore the homogeneous equalities and inequalities
in Necessary constrain the original match at three.
-/
noncomputable section
namespace Turns.Reversal.Poles
open Walk

theorem Normalized.necessary {Q : ℚ} {s : ℂ_[3]} {A B D : Mat ℂ_[3]}
    {p : Pt (integers ℂ_[3])} (h : Normalized Q s A B D p) (hq : Q ≠ 0) :
    Necessary A D := by
  let _ := residue_char CycleScale.norm_three
  have ht := h.classify CycleScale.norm_three residue valnorm_lt certified_primary decoded
    decoded.homogeneous (Rad.Grid.charts Finite.rooted_archive Finite.rooted_22)
  have hS := (or_assoc.mpr ht).resolve_right (h.isolated_false CycleScale.norm_three hq)
  have hs : ‖s‖ < 1 := by
    rcases h.scale with rfl | hlt
    · exact (unit_straight_excluded hq h hS).elim
    · exact hlt.1
  have hd : residue (p 3) = 0 := by_contra (h.both_units_false hq hs hS)
  rcases hS with h₁ | h₂
  · exact (no_first hq h hs (h.first hs h₁ hd)).elim
  obtain ⟨u,hu⟩ := ((unit_iff_norm_one (p 2)).mpr (norm_unit _ h₂.1)).exists_left_inv
  have hn : ‖(u : ℂ_[3])‖ = 1 :=
    (unit_iff_norm_one _).mp (isUnit_iff_exists_inv.mpr ⟨_,hu⟩)
  obtain ⟨h',hs'⟩ := h.pole_scale hs u hn
  rcases signed_scale hu h₂ hd with hpos | hneg
  · exact (h'.second_necessary hs' CycleScale.norm_three hpos).unscale
  · exact (ReversalMoment.third_complete hq h' hs' hneg CycleScale.norm_three).elim

variable {q : ℚ} {A B D : Mat ℂ_[3]}

theorem necessary_at_three (hq : q ≠ 0)
    (h : Matches Pressure.coeff (algebraMap ℚ ℂ_[3] q) (ruleOf A B D)) :
    Necessary A D := by
  obtain ⟨s,hs,hp,hs'⟩ := exists_scale (compressed A B D)
  let p : Pt (integers ℂ_[3]) := fun j => ⟨s ^ weight j * compressed A B D j,hp j⟩
  have hnorm : Normalized (-2/q) s (s • A) (s • B) (s • D) p :=
    ⟨hs,hs', funext fun j => (compressed_scale s A B D j).symm,scaled_solution hq h s⟩
  exact (hnorm.necessary (div_ne_zero (by norm_num) hq)).unscale

theorem match_necessary (hq : q ≠ 0)
    (h : Matches Pressure.coeff (algebraMap ℚ ℂ_[3] q) (ruleOf A B D)) :
    D.trace ≠ 0 ∧ D.det ≠ 0 ∧ A.trace ≠ 0 ∧ (A-D).trace ≠ 0 ∧ (A-D).trace^2 = 4*(A-D).det := by
  have hn := necessary_at_three hq h
  exact ⟨hn.trD,hn.detD,hn.trA,hn.trDiff,hn.disc⟩

theorem match_more (hq : q ≠ 0)
    (h : Matches Pressure.coeff (algebraMap ℚ ℂ_[3] q) (ruleOf A B D)) :
    (A*D-D*A).det ≠ 0 ∧ A.trace^2 ≠ 4*A.det ∧ (A*D).trace ≠ 0 := by
  have hn := necessary_at_three hq h
  exact ⟨hn.comm,hn.simple,hn.mixed⟩

end Turns.Reversal.Poles
