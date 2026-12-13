import DoroIntegration.ZStar
import DoroIntegration.OddOrder

/-! The involution obstruction now has no external hypotheses. -/

namespace Doro.Imported

theorem fusion : SimpleInvolutionFusion := simpleInvolutionFusion_of_zStar zStar evenOrder

theorem moved_involution {B : Type} [Group B] [Finite B] [IsSimpleGroup B]
    {r s : MulAut B} (hn : ¬ IsMulCommutative B) (T : AutomorphismTriality r s)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) :
    ∃ t : B, orderOf t = 2 ∧ ¬ IsConj (r t) t :=
  exists_moved_involution_of_fusion fusion hn T hm

end Doro.Imported
