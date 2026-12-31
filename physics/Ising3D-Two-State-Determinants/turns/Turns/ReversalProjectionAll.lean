import Turns.ReversalProjectionCast
import Turns.ReversalProjectionMomentsNumerator
import Turns.ReversalProjectionVanish
import Turns.ReversalProjectionTaylor

/-!
# From a scalar trace law to the all-orders repeated-pole input

Only the scalar identity in positive orders remains to be supplied.
The coefficient extraction, integral Euler rows, denominator support,
amplitude vanishing, and exposed linear and quadratic sectors follow here.
-/
noncomputable section
namespace Turns.ReversalMixed
open Reversal.Poles Projection Projection.Mixed

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] {c : ℚ}

theorem Raw.TraceIdentity.ofScalarOver (law : Raw.ScalarOver K)
    {v : integers K} (hv : 2*v = 1) (M B P E Q : integers K) :
    Raw.TraceIdentity v M B P E Q := by
  rintro ⟨a,b,d⟩
  rw [Raw.normalized_map]
  have hv' : 2 * (integers K).subtype v = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (integers K).subtype hv
  exact Raw.trace_total _ _ _ _ _ _ law hv' a b d

theorem LeadingInput.ofScalarOver (law : Raw.ScalarOver K)
    {x : RepeatScaled c K} {v : integers K} (hv : 2*v = 1) : LeadingInput x :=
  LeadingInput.ofTraceIdentity hv (Raw.TraceIdentity.ofScalarOver law hv x.M x.B)

end Turns.ReversalMixed
