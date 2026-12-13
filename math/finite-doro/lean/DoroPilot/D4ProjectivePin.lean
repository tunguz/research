import DoroPilot.D4Pinning
import DoroPilot.D4ProjectiveKernel

/-! # The projective split D₄ root group and its pinned simple root elements -/

namespace Doro.D4

/-- The elementary group of the eight-dimensional split form modulo scalar signs,
the vector Chevalley realization of the projective split group of type D₄. -/
abbrev Projective (F : Type*) [Field F] := elementary F ⧸ scalarSubgroup F

def projectivePin {F : Type*} [Field F] (node : Node) (opposite : Bool) (t : F) : Projective F :=
  QuotientGroup.mk' _ (pinRoot node opposite t)

end Doro.D4
