import Turns.ReversalProjectionFaceLog

/-!
# The active axis with both explicit markers retained

Here `r` is ρ and `a` is the explicit a₀ coordinate. No moment
functional has been applied to the last two axes yet.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open Turns.Reversal.ProjectionMoments
variable {R : Type*} [CommRing R]

def data (B P Q r a : R) : Input R := ⟨a,1,B,r,0,P,Q,1⟩

def passive (B r a y : R) : R := 1+y*(r+(B-1)*a)

def den (B r a y : R) : R :=
  (1+y*(r-1-a))*(1+y*(r+(B-1)*a))-2*y*B*a*(1+y*(r-1-a)+y*B*(1+a))

def num (B P Q r a y : R) : R :=
  (1-a)^2*(y*(P+2*r)*(1+y*(r+(B-1)*a))-2*y^2*B*a*(P+Q+r)-2*y^2)

end Turns.ReversalMixed.Phase.Explicit
