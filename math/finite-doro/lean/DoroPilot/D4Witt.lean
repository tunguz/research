import DoroPilot.D4OrthogonalGeneration
import DoroPilot.D4WallRank
import DoroPilot.D4WallStep

/-! # Orthogonal involutions via Witt extension and the determinant of the Wall form -/

namespace Doro.D4

theorem wittExtension (F : Type*) [Field F] : WittExtension F := by
  intro U V e iso
  obtain ⟨g,_,hg,he⟩ := extend_isometry U (V.subtype.comp e.toLinearMap)
    (Subtype.val_injective.comp e.injective) iso
  exact ⟨g,hg,he⟩

theorem orthogonalRankTable_of_oddForms {F : Type*} [Field F]
    (cl : OddFormClassification F) : OrthogonalRankTable F :=
  orthogonalRankTable_of_forms (wittExtension F) cl (wallSpinor F)

end Doro.D4
