import DoroIntegration.Catalogue
import DoroIntegration.Recognition
import DoroIntegration.D4Structure

/-! # Recognition and the finite Doro theorem on the TauCeti list -/

namespace Doro.Imported

/-- Transport the triality action to its classified carrier. Only that carrier
needs to be finite and simple, which follows from the given isomorphism. -/
theorem recognize (list : TauCeti.ClassificationStatement.{0})
    (data : ∀ i : TauCeti.CFSGIndex, Entry i.Group) :
    LiebeckRecognition := by
  intro B _ _ _ r s hn T hm
  obtain ⟨i,⟨e⟩⟩ := list B
  let _ : Finite i.Group := Finite.of_equiv B e.toEquiv
  let _ : IsSimpleGroup i.Group := e.symm.isSimpleGroup
  have hn' : ¬ IsMulCommutative i.Group := fun h => hn (e.symm.isMulCommutative.mp h)
  have hm' : ∃ y : i.Group, ((e.symm.trans r).trans e) y ≠ y ∨
      ((e.symm.trans s).trans e) y ≠ y := by
    obtain ⟨x,h|h⟩ := hm
    · refine ⟨e x, Or.inl ?_⟩
      change e (r (e.symm (e x))) ≠ e x
      rw [e.symm_apply_apply]
      exact e.injective.ne h
    · refine ⟨e x, Or.inr ?_⟩
      change e (s (e.symm (e x))) ≠ e x
      rw [e.symm_apply_apply]
      exact e.injective.ne h
  obtain ⟨F,_,_,⟨j⟩⟩ := (data i).projective (T.transport e.symm) hn' hm'
    (moved_involution hn' (T.transport e.symm) hm')
  obtain ⟨d,hr,hs⟩ := T.identify_pair splitD4Tables hn hm
    (j.trans e.symm)
  refine ⟨F,inferInstance,inferInstance,d,?_⟩
  rw [hr, hs, D4.diagramHom_range]

variable (list : TauCeti.ClassificationStatement.{0}) (sp : SporadicBound)

include list sp

theorem liebeck_of_catalogue : LiebeckRecognition :=
  recognize list (entries sp)

theorem hall_of_catalogue : HallLiebeckRecognition :=
  hallLiebeckRecognition_of_liebeck (liebeck_of_catalogue list sp)

theorem q0_of_catalogue : Q0 :=
  q0_of_liebeckRecognition (liebeck_of_catalogue list sp)

theorem finiteDoro_of_catalogue : FiniteDoro :=
  finiteDoro_of_Q0 (q0_of_catalogue list sp)

end Doro.Imported
