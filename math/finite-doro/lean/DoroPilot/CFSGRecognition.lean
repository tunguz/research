import DoroPilot.D4StandardTables
import DoroPilot.D4Recognition
import DoroPilot.HallConverse
import DoroPilot.InvolutionFusion
import DoroPilot.SimpleGroupList

/-!
# From the finite simple group list and ordinary tables to Liebeck recognition

There is no triality or loop hypothesis in the external data. The proofs give
both the ordered generators and the unlabelled versions of recognition.
-/

namespace Doro

/-- Outer structure, torus lifts, and two ordinary involution-class facts.
Only projective groups reached as ordinary simple groups are needed. -/
def D4AutomorphismTables : Prop :=
  ∀ (F : Type) [Field F] [Finite F] [IsSimpleGroup (D4.Projective F)],
    ∃ (Φ : Subgroup (MulAut (D4.Projective F))) (D : D4.OuterData F Φ), D4.AdjointData D

variable {B : Type} [Group B] [Finite B] [IsSimpleGroup B] {r s : MulAut B}

/-- Given a group isomorphism to the split model, choose one which intertwines
the ordered pair. No part of the initial isomorphism needs to respect the action. -/
theorem AutomorphismTriality.identify_pair (T : AutomorphismTriality r s)
    (tables : D4AutomorphismTables) (hn : ¬ IsMulCommutative B)
    (hm : ∃ x, r x ≠ x ∨ s x ≠ x) {F : Type} [Field F] [Finite F]
    (e : D4.Projective F ≃* B) :
    ∃ j : D4.Projective F ≃* B, (j.trans r).trans j.symm = D4.graphRotation F ∧
      (j.trans s).trans j.symm = D4.graphReflection F := by
  let _ : IsSimpleGroup (D4.Projective F) := e.isSimpleGroup
  obtain ⟨Φ,D,A⟩ := tables F
  have hr : (e.trans r).trans e.symm ∉ (MulAut.conj : D4.Projective F →* _).range := by
    rintro ⟨g,hg⟩
    apply T.rotation_outer hn hm
    refine ⟨e g, ?_⟩
    apply MulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change e g * e y * (e g)⁻¹ = r (e y)
    rw [← map_inv, ← map_mul, ← map_mul]
    change e (MulAut.conj g y) = _
    rw [hg]
    exact e.apply_symm_apply _
  obtain ⟨d,hr',hs'⟩ := D.normalize (T.transport e) hr
  obtain ⟨j,hj,hj'⟩ := D4.graph_pair_conjugate (D4.graphClassData_of_adjoint A) _ _
    ((T.transport e).transport d) hr' hs'
  exact ⟨(j.trans d).trans e, hj, hj'⟩

/-- Recognition from ordinary simple group tables and fusion of involutions. -/
theorem liebeckRecognition_of_fusion (table : SimpleGroupTable) (aut : D4AutomorphismTables)
    (fusion : SimpleInvolutionFusion) : LiebeckRecognition := by
  intro B _ _ _ r s hn T hm
  obtain ⟨F,_,_,⟨e⟩⟩ := T.projective_of_moved_class table hn hm
    (exists_moved_involution_of_fusion fusion hn T hm)
  obtain ⟨j,hr,hs⟩ := T.identify_pair aut hn hm e
  refine ⟨F,inferInstance,inferInstance,j,?_⟩
  rw [hr, hs, D4.diagramHom_range]

theorem liebeckRecognition_of_tables (table : SimpleGroupTable) (aut : D4AutomorphismTables)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder) : LiebeckRecognition :=
  liebeckRecognition_of_fusion table aut (simpleInvolutionFusion_of_zStar zstar even)

theorem hallLiebeckRecognition_of_tables (table : SimpleGroupTable) (aut : D4AutomorphismTables)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder) : HallLiebeckRecognition :=
  hallLiebeckRecognition_of_liebeck (liebeckRecognition_of_tables table aut zstar even)

theorem q0_of_tables (table : SimpleGroupTable) (aut : D4AutomorphismTables)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder) : Q0 :=
  q0_of_liebeckRecognition (liebeckRecognition_of_tables table aut zstar even)

theorem finiteDoro_of_tables (table : SimpleGroupTable) (aut : D4AutomorphismTables)
    (zstar : GlaubermanZStar) (even : SimpleEvenOrder) : FiniteDoro :=
  finiteDoro_of_Q0 (q0_of_tables table aut zstar even)

end Doro
