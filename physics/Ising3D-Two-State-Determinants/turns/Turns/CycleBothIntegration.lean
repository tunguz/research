import Turns.CycleBothThreeBase
import Turns.CycleBothBackward

/-! # Excluding the two-unit straight residue at a pole -/

noncomputable section

namespace Turns.CycleBoth
open PowerSeries Reversal.Poles

theorem backward_zero_at_three (r : Fin 8 → integers ℂ_[3])
    (hs : ReversalTensor.IsStraight (residue ∘ r)) (hu : residue (r 3) ≠ 0)
    (hdec : Decay.Decays (Ideal.span {(3 : integers ℂ_[3])})
      (ct (logDer (ReversalTensor.series (ReversalTensor.restore r)))))
    (n : ℕ) (hn : 0 < n) :
    coeff n (ct (logDer (ReversalTensor.series (ReversalTensor.restore r)))) = 0 := by
  obtain ⟨u,v,ha,hd,hu,hv⟩ := unit_roots (r 0) (r 3) hu
  let _ := three_hausdorff CycleScale.norm_three
  exact backward_zero (R := ↥(integers ℂ_[3])) (k := ClosedResidue ℂ_[3])
    (Ideal.span {(3 : integers ℂ_[3])}) residue residue_radical
    r hs u v ha hd hu hv hdec n hn

end Turns.CycleBoth

namespace Turns.Reversal.Poles
open Walk CycleBoth

/-- Neither straight residue stratum admits a pole with two unit straight roots.
Backward vanishing would contradict the nonzero fourth pressure row. -/
theorem Normalized.both_units_false {Q : ℚ} (hq : Q ≠ 0)
    {s : ℂ_[3]} {A B D : Mat ℂ_[3]} {p : Pt (integers ℂ_[3])}
    (h : Normalized Q s A B D p) (hs : ‖s‖ < 1)
    (hS : Stratum1 (residue ∘ p) ∨ Stratum2 (residue ∘ p)) (hd : residue (p 3) ≠ 0) : False := by
  let _ := residue_char CycleScale.norm_three
  exact h.euler_four_ne hq
    (backward_zero_at_three p (straight_of_strata hS) hd (h.euler_decays hs) 2 (by decide))

end Turns.Reversal.Poles
