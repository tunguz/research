import Turns.CycleTraceAxisEval

/-! Projection of the slow coefficients after evaluating the polynomial variables. -/
noncomputable section
namespace Turns.Leading.TraceWord.Phase

open PowerSeries CycleSeries CyclicRays

variable (R : Type*) [CommRing R] (j : Fin 3)

private theorem atAxis_pairPower (z x : Phase) (m : ℕ) :
    atAxis R j (pairPower z x m) = pairPower (atAxis R j z) (atAxis R j x) m := by
  induction m using Nat.twoStepInduction with
  | zero => rw [pairPower, pairPower, map_ofNat]
  | one => rw [pairPower, pairPower]
  | more n h₀ h₁ => rw [pairPower, pairPower, map_sub, map_mul, map_mul, h₀, h₁]

theorem slowV_at (d : ℕ) :
    atAxis R j (coeff d slowV) = phase R (j,true) ^ (d+1) + phase R (j,false) ^ (d+1) - 2 := by
  rw [slowV, coeff_mk, coeffV, map_sub, atAxis_pairPower]
  simp only [map_sub, map_ofNat, map_one, atAxis_tau, atAxis_delta]
  rw [← phase_prod R j, delta,
    show ∀ (p q : S R), 2 - (1 - p*q) - (1-p)*(1-q) = p+q by intros; ring,
    sub_sub_cancel, pairPower_eq]

theorem markedV_at (d : ℕ) :
    atAxis R j (coeff d markedV) =
      ↑(d+1 : ℕ) * (phase R (j,true) ^ (d+1) + phase R (j,false) ^ (d+1)) := by
  rw [markedV, coeff_mk, map_mul, map_natCast, map_add, slowV_at, map_ofNat,
    sub_add_cancel]

end Turns.Leading.TraceWord.Phase
