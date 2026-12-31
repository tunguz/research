import Turns.PrecisionEndpoint
import Turns.CycleResidue
import Turns.CycleRowBridge
import Turns.CycleRowDivided
import Turns.CycleScaleActive
import Turns.Pressure22

/-!
# Combining the polynomial data and the pole argument for cyclic turns

The trace polynomials and the divided eighteenth row are obtained here
from the walk model. Only their finite congruences and memberships in
characteristic three enter this combination.
-/

namespace Turns.CycleResidue

open CycleScale Residue Walk

/-- The divided row before reduction. Divisibility is a theorem over the
integral polynomial ring, so no choice of residue lifts is needed here. -/
noncomputable def dividedRow : CycleRow.ZPoly := Classical.choose CycleRow.divided

theorem dividedRow_spec : 3 * dividedRow = CycleRow.T 18 - CycleRow.T 6 ^ 3 :=
  (Classical.choose_spec CycleRow.divided).symm

theorem exclude {q : ℚ} (hq : q ≠ 0) {rows : ℕ → Poly}
    (hc : Certificates rows) (hr : CycleRow.Congruences rows dividedRow) :
    ¬ CyclicOver q := by
  intro h
  obtain ⟨s,p,hs,hp,hu,hsmall,hn,hm⟩ := pole hq h hc (fun _ _ _ hz =>
    CycleRow.traceRows_of_congruences dividedRow_spec hr ρ hz) Pressure.z_twenty_two
  obtain ⟨s',δ,a,b,u,c,d,hs',hδ,ha,hb,hu',hc',hd,_,hne,hrev,hm'⟩ :=
    first_active hs hp hu hsmall hn hm
  exact mul_ne_zero hne hne (Precision.one_active norm_three hs' hδ ha hb hu' hu' hc' hd hrev hm')

end Turns.CycleResidue
