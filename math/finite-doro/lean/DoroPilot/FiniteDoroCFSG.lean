import DoroPilot.CFSGRecognition
import DoroPilot.D4GraphClasses

/-!
# Liebeck recognition and finite Doro from standard finite group results

The simple group list, automorphism data, ordinary involution tables and
two general finite group theorems are separate hypotheses. No statement
about triality actions or Moufang loops occurs in any of them.
-/

namespace Doro

/-- The split D₄ automorphism structure and the graph-field part of the
adjoint involution theorem. No pure graph class bound is included. -/
def SplitD4Structure : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [IsSimpleGroup (D4.Projective F)],
    ∃ (Φ : Subgroup (MulAut (D4.Projective F))) (D : D4.OuterData F Φ),
      D4.TorusLifts D ∧ D4.GraphFieldClasses D

/-- Alternative to adjoint involution conjugacy using Lang–Steinberg
and the fixed-point realization of the adjoint group. -/
def SplitD4Lang : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [IsSimpleGroup (D4.Projective F)],
    ∃ (Φ : Subgroup (MulAut (D4.Projective F))) (D : D4.OuterData F Φ),
      D4.TorusLifts D ∧ ∀ f ∈ Φ, f ≠ 1 → f*f = 1 → LangData D.inndiag (D4.graphReflection F * f)

theorem splitD4Structure_of_lang (lang : SplitD4Lang) : SplitD4Structure := by
  intro F _ _ _
  obtain ⟨Φ,D,tor,L⟩ := lang F
  exact ⟨Φ,D,tor,D4.graphFieldClasses_of_lang D L⟩

theorem d4AutomorphismTables_of_structure (split : SplitD4Structure) : D4AutomorphismTables := by
  intro F _ _ _
  obtain ⟨Φ,D,tor,field⟩ := split F
  exact ⟨Φ,D,⟨D4.graph_classes F,tor,field⟩⟩

section

variable {ι : Type*} {G : ι → Type} [∀ i, Group (G i)]
variable (list : ClassificationStatement G) (family : SimpleFamilyData G)
    (split : SplitD4Structure)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder)

include list family split in
/-- An alternative with a single involution-fusion premise in place of Z* and even order. -/
theorem liebeckRecognition_of_cfsg_fusion (fusion : SimpleInvolutionFusion) : LiebeckRecognition :=
  liebeckRecognition_of_fusion (simpleGroupTable_of_classification list family)
    (d4AutomorphismTables_of_structure split) fusion

include list family split zstar even

/-- Recognition of the ordinary simple group and its automorphism subgroup. -/
theorem liebeckRecognition_of_cfsg : LiebeckRecognition :=
  liebeckRecognition_of_tables (simpleGroupTable_of_classification list family)
    (d4AutomorphismTables_of_structure split) zstar even

/-- The split-extension formulation, including the conjugacy of the complement. -/
theorem hallLiebeckRecognition_of_cfsg : HallLiebeckRecognition :=
  hallLiebeckRecognition_of_liebeck (liebeckRecognition_of_cfsg list family split zstar even)

/-- The zero-3-core assertion in Theorem 3.4 of the finite Doro manuscript. -/
theorem q0_of_cfsg : Q0 :=
  q0_of_liebeckRecognition (liebeckRecognition_of_cfsg list family split zstar even)

/-- The finite Doro conclusion. The group list alone does not supply the other premises. -/
theorem finiteDoro_of_cfsg : FiniteDoro :=
  finiteDoro_of_Q0 (q0_of_cfsg list family split zstar even)

end

end Doro
