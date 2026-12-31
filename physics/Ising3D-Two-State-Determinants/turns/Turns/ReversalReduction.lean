import Turns.CommonUniform
import Turns.ReversalNoBack
import Turns.ReversalFirst
import Turns.ReversalSharedRemaining
import Turns.ReversalPolesRadDone
import Turns.ReversalMomentFinal

/-! # Exact reduction to the secondary chart at three

No certificate or expansion hypotheses remain in this reduction.
The converse rescales by the inverse physical scale before specializing.
-/
noncomputable section
namespace Turns.Reversal.Poles
open Walk

theorem radical_checked : RadicalChecks (subIdeal rootedRows rChart) :=
  Rad.Grid.radical (Rad.archive_valid Finite.rooted_archive Finite.rooted_22)

theorem no_first {Q : ℚ} (hq : Q ≠ 0) {s : ℂ_[3]} {A B D : Mat ℂ_[3]}
    {p : Pt (integers ℂ_[3])} (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (hp : FirstCase p) : False := by
  obtain ⟨ha,hb,hr,hd,he,hg,hh,hi⟩ := h.first_bounds hp
  exact ReversalFirst.excluded CycleScale.norm_three Shared.shortTables hq h.nonzero hs
    h.eq ha hb hr hd he hg hh hi

theorem repeated_of_uniform {q : ℚ} (hq : q ≠ 0) (hu : UniformOver q) :
    Nonempty (RepeatScaled (-2/q) ℂ_[3]) := by
  have hQ : -2 / q ≠ 0 := div_ne_zero (by norm_num) hq
  obtain ⟨s,A,B,D,p,h,hs,h₁|h₂|h₃⟩ :=
    three hq hu certified_primary Finite.rooted_archive radical_checked
  · exact (no_first hQ h hs h₁).elim
  · obtain ⟨x,_⟩ := h.repeat_reduction hs h₂ CycleScale.norm_three hQ
    exact ⟨x⟩
  · exact (ReversalMoment.third_complete hQ h hs h₃ CycleScale.norm_three).elim

theorem uniform_iff_repeated {q : ℚ} (hq : q ≠ 0) :
    UniformOver q ↔ Nonempty (RepeatScaled (-2/q) ℂ_[3]) := by
  refine ⟨repeated_of_uniform hq, ?_⟩
  rintro ⟨x⟩
  have hm := x.rows.unscale (div_ne_zero (by norm_num) hq) x.ne
  have hn : (-2 : ℂ_[3]) / ((-2/q : ℚ) : ℂ_[3]) = algebraMap ℚ ℂ_[3] q := by
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat]
    change (-2 : ℂ_[3]) / (-2 / (q : ℂ_[3])) = (q : ℂ_[3])
    exact div_div_cancel₀ (by norm_num)
  rw [hn,scaled_rule,ruleOf] at hm
  obtain ⟨K,hK,φ,hφ,h⟩ := hm.specialize
  rw [map_rule,hφ] at h
  exact ⟨K,hK,_,_,_,h⟩

end Turns.Reversal.Poles

namespace Turns
open Walk Reversal.Poles

theorem common_iff_repeated {q : ℚ} (hq : q ≠ 0) :
    (∃ T : Blocks ℂ, (∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (gauge P T)) ∧
      IsingIdentity (algebraMap ℚ ℂ q) T) ↔ Nonempty (RepeatScaled (-2/q) ℂ_[3]) := by
  rw [common_uniform_iff,← uniform_over_iff,uniform_iff_repeated hq]

theorem common_finite_iff_repeated :
    CommonFinite ↔ ∀ q : ℚ, q ≠ 0 → IsEmpty (RepeatScaled (-2/q) ℂ_[3]) := by
  rw [common_finite_uniform_iff]
  exact forall_congr' fun q => forall_congr' fun hq => by
    rw [uniform_iff_repeated hq, not_nonempty_iff]

end Turns
