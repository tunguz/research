import DoroIntegration.Fusion
import DoroPilot.FiniteDoroCFSG

/-!
# Recognition after importing Z* and the odd order theorem

The classification and the family data are still parameters here.
The catalogue specialization is in DoroIntegration.Catalogue.
-/

namespace Doro.Imported

variable {ι : Type*} {G : ι → Type} [∀ i, Group (G i)]
variable (list : ClassificationStatement G) (family : SimpleFamilyData G) (split : SplitD4Structure)
include list family split

theorem liebeck : LiebeckRecognition :=
  liebeckRecognition_of_cfsg_fusion list family split fusion

theorem hall : HallLiebeckRecognition :=
  hallLiebeckRecognition_of_liebeck (liebeck list family split)

theorem q0 : Q0 := q0_of_liebeckRecognition (liebeck list family split)

theorem finiteDoro : FiniteDoro := finiteDoro_of_Q0 (q0 list family split)

end Doro.Imported
