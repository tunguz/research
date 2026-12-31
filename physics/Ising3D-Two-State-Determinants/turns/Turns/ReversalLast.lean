import Turns.ReversalReduction
import Turns.ReversalMixedFinish
import Turns.ReversalStraightIdentities

/-! # The last branch of the uniform problem -/
noncomputable section
namespace Turns
open Walk Reversal Reversal.Poles

theorem uniform_iff_straight {q : ℚ} (hq : q ≠ 0) :
    UniformOver q ↔ ∃ x : RepeatScaled (-2/q) ℂ_[3], residue x.B = 0 := by
  rw [uniform_iff_repeated hq]
  exact ⟨fun ⟨x⟩ => ⟨x,ReversalMixed.exclude x CycleScale.norm_three
      (div_ne_zero (by norm_num) hq)⟩, fun ⟨x,_⟩ => ⟨x⟩⟩

namespace Reversal.Straight.Taylor
variable (h : Identities ℂ_[3])
include h

theorem Identities.empty {c : ℚ} (hc : c ≠ 0) : IsEmpty (RepeatScaled c ℂ_[3]) := by
  constructor
  intro x
  have h₃ := CycleScale.norm_three
  have hb := ReversalMixed.exclude x h₃ hc
  exact chart_exclusion x h₃ hb (x.pEq_ne hc) ((h.expanded h₃ hc hb).chart h₃ hc hb)

theorem Identities.finite : CommonFinite :=
  common_finite_iff_repeated.mpr fun _ hq => h.empty (div_ne_zero (by norm_num) hq)

theorem Identities.no_uniform (μ : ℂ) (A B C : Mat ℂ) :
    ¬ IsingIdentity μ (rule A C (fun _ _ => B)) :=
  fun hi => by
    obtain ⟨q,rfl⟩ := Rational.identity_multiplier hi
    have hq : q ≠ 0 := fun he => hi.nonzero (by rw [he, map_zero])
    have hu := (uniform_over_iff q).mpr ⟨A,C,B,hi⟩
    obtain ⟨x⟩ := repeated_of_uniform hq hu
    exact (h.empty (div_ne_zero (by norm_num) hq)).false x

theorem Identities.no_match {K : Type*} [Field K] [CharZero K]
    (μ : K) (A B C : Mat K) :
    ¬ Matches Pressure.coeff μ (rule A C (fun _ _ => B)) := by
  intro hm
  obtain ⟨L,hL,φ,_,hφ⟩ := hm.specialize
  rw [map_rule] at hφ
  obtain ⟨q,hq⟩ := Rational.multiplier_numberField hφ
  rw [← hq] at hφ
  obtain ⟨X,Y,Z,hf⟩ := (uniform_over_iff q).mp ⟨L,hL,_,_,B.map φ,hφ⟩
  exact h.no_uniform _ X Z Y hf

end Reversal.Straight.Taylor
end Turns
