import Turns.ReversalProjectionRows
import Turns.ReversalMixedPhaseExplicitTensorDefs

noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
variable {R : Type*} [CommRing R]

def dr (_B P _Q y : R) := y*(2-y)*(y*(P-2*y))-y*(2+P*y)*(1-y)
def da (B P Q y : R) := (-y+y*(B-1)*(1-y)-2*y*B*(1-y+y*B))*(y*(P-2*y)) -
   (-2*y*(P-2*y)+y^2*P*(B-1)-2*y^2*B*(P+Q))*(1-y)

end Turns.ReversalMixed.Phase.Explicit
