import DoroPilot.HallTriality
import DoroPilot.SplitRecognitionTransport
import DoroPilot.LiebeckRecognition

/-!
# The finite Doro theorem from Hall's formulation of Liebeck recognition

This is the split-extension form of Hall, *Locally finite simple Moufang loops*,
Theorem 3.4, specialized to the standard complement. It asks for an isomorphism
of the ambient groups preserving the simple kernel and complement as subgroups.
-/

namespace Doro

open SemidirectProduct

local notation "SymThree" => Equiv.Perm (Fin 3)

/-- Finite simple recognition with its complement, as in Hall, Theorem 3.4.
The distinguished class is the conjugacy class of a standard transposition.
The conclusion does not label the generators of the complement. -/
def HallLiebeckRecognition : Prop :=
  ∀ (B : Type) [Group B] (φ : SymThree →* MulAut B),
    let G := B ⋊[φ] SymThree
    let D := Set.range (rc (inr s3PermFrame.σ : G))
    let C := (inr : SymThree →* G).range
    HallTriality.IsRecognizable D (rightHom : G →* SymThree) →
    Subgroup.closure ((C : Set G) ∩ D) = C →
    ∃ (F : Type) (_ : Field F) (_ : Finite F)
      (e : (D4.Projective F ⋊[D4.diagramHom F] SymThree) ≃* G),
      (inl : D4.Projective F →* _).range.map e.toMonoidHom = (inl : B →* G).range ∧
      (inr : SymThree →* _).range.map e.toMonoidHom = C

/-- The ambient recognition conclusion identifies the conjugacy class of the graph
subgroup for the original action, including when faithfulness was unknown at entry. -/
theorem liebeckRecognition_of_hall (h : HallLiebeckRecognition) : LiebeckRecognition := by
  intro B _ _ _ r s hn T hm
  let φ := (HallTriality.frame T).toPermHom
  obtain ⟨F, _, _, e, hB, hC⟩ := h B φ
    (HallTriality.ambient_recognizable T hn hm) (HallTriality.standard_complement T).2
  obtain ⟨j, hj⟩ := splitRecognition_actionRange (D4.diagramHom F) φ e hB hC
  let c := (MulAut.congr j.symm).toMonoidHom
  refine ⟨F, inferInstance, inferInstance, j, ?_⟩
  have hc : (φ.range).map c = (D4.diagramHom F).range := by
    ext v
    rw [hj v]
    constructor
    · rintro ⟨a, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨φ q, ⟨q, rfl⟩, rfl⟩
  have hgen : φ.range = Subgroup.closure {r,s} := HallTriality.frame_actionRange T
  rw [hgen, MonoidHom.map_closure, Set.image_pair] at hc
  exact hc

theorem q0_of_hallLiebeckRecognition (h : HallLiebeckRecognition) : Q0 :=
  q0_of_liebeckRecognition (liebeckRecognition_of_hall h)

/-- A finite Moufang loop with trivial nucleus has trivial commutant,
given the finite simple group and complement recognition theorem. -/
theorem finiteDoro_of_hallLiebeckRecognition (h : HallLiebeckRecognition) : FiniteDoro :=
  finiteDoro_of_liebeckRecognition (liebeckRecognition_of_hall h)

end Doro
