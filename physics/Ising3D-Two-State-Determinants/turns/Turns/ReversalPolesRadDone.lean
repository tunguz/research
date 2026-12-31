import Turns.ReversalPolesRadSupport12
import Turns.ReversalPolesRadSupport13
import Turns.ReversalPolesRadSupport22
import Turns.ReversalPolesRadSupport23
import Turns.ReversalPolesRadSupport32
import Turns.ReversalPolesRadSupport41
import Turns.ReversalPolesRadSupport42
import Turns.ReversalPolesRadSupport51
import Turns.ReversalPolesRadSupport52
import Turns.ReversalPolesRadSupport62

/-!
# The six radical checks on the nonzero chart

Each identity is proved over the fixed five-variable chart in characteristic
three. The third reductions for cases two, four and five coincide. The second
reduction already gives zero in cases three and six.
-/

noncomputable section
namespace Turns.Reversal.Poles.Rad.Grid

theorem radical {J : Ideal Poly} (hg : Valid J archive) : RadicalChecks J := by
  apply (six_iff J).mp
  intro t ht
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (direct J q0) (step_checked hg witness12 check12)
      (step_checked hg witness13 check13)
  · exact finish (direct J q4) (step_checked hg witness22 check22)
      (step_checked hg witness23 check23)
  · exact finish (direct J q5) (step_checked hg witness32 check32) (empty J)
  · exact finish (step_checked hg witness41 check41) (step_checked hg witness42 check42)
      (step_checked hg witness23 check23)
  · exact finish (step_checked hg witness51 check51) (step_checked hg witness52 check52)
      (step_checked hg witness23 check23)
  · exact finish (direct J (q2 ++ neg q3)) (step_checked hg witness62 check62) (empty J)

theorem charts {R : ℕ → Poly} (ha : Finite.ArchiveRows R)
    (h22 : row R 22 = Finite.polynomial Finite.F22) : ChartChecks R :=
  Finite.chart_checks ha (radical (archive_valid ha h22))

end Turns.Reversal.Poles.Rad.Grid
