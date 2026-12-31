import Turns.ReversalProjectionFluxOldBase

/-! # Axis factors removed from the old determinant at the second scale -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries Infinity.Jet

variable (K : Type*) [Field K] (m N : ℕ) (j : Fin 3)

def oldDen :=
  let i := Old.i K m N j
  let s := Old.s K
  if i.active then (-s.T+i.w-s.ρ)*i.u else 1+s.r-i.W

theorem oldDen_passive (h : ¬j.val < m) :
    oldDen K m N j = 1 + C (x K).val - C (W K j) := by
  simp [oldDen,Old.i,Transform.phase,h,Old.s,Transform.second]

theorem oldDen_active (h : j.val < m) :
    oldDen K m N j =
      (-(X*C ((x K)⁻¹).val)+(1+X^2*C ((x K)⁻¹).val-C (U K j))-X)*
        (Transform.scale (x K) * geom (Transform.scale (x K) * C (U K j)) N) := by
  simp [oldDen,Old.i,Transform.phase,h,Old.s,Transform.second]

end Turns.Reversal.Straight.Flux
