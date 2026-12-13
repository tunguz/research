import DoroIntegration
import CFSG.Statement
import CFSG.HardMathSupport.Timmesfeld.Proving.SporadicOuterLeTwo

/-! Finite Doro from the two upstream proofs. See README for build instructions. -/

namespace Doro.Imported

theorem liebeck_of_full_cfsg : LiebeckRecognition :=
  liebeck_of_catalogue CFSG.classification_finite_simple_groups
    CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds

theorem hall_of_full_cfsg : HallLiebeckRecognition :=
  hallLiebeckRecognition_of_liebeck liebeck_of_full_cfsg

theorem q0_of_full_cfsg : Q0 :=
  q0_of_liebeckRecognition liebeck_of_full_cfsg

theorem finiteDoro_of_full_cfsg : FiniteDoro :=
  finiteDoro_of_Q0 q0_of_full_cfsg

#print axioms CFSG.classification_finite_simple_groups
#print axioms CFSG.HardMathSupport.Timmesfeld.Proving.sporadicOuterLeTwo_holds
#print axioms Doro.Imported.liebeck_of_full_cfsg
#print axioms Doro.Imported.hall_of_full_cfsg
#print axioms Doro.Imported.q0_of_full_cfsg
#print axioms Doro.Imported.finiteDoro_of_full_cfsg

end Doro.Imported
