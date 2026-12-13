import DoroPilot.D4RankClasses
import DoroPilot.D4StepSymmetry

/-! # Eichler transformations as words in orthogonal symmetries -/

namespace Doro.D4

variable {F : Type*} [Field F]

private def unitSymmetry {u : Vector F} (h : form u = 1) : Vector F ≃ₗ[F] Vector F where
  toLinearMap := symmetry u
  invFun := symmetry u
  left_inv := symmetry_involutive h
  right_inv := symmetry_involutive h

private theorem unitSymmetry_isSymmetry {u : Vector F} (h : form u = 1) :
    IsSymmetry (unitSymmetry h).toEquiv u := by
  refine ⟨by rw [h]; exact one_ne_zero, ?_⟩
  intro x
  rw [h, div_one]
  exact symmetry_apply u x

/-- Orthogonal transformation in a totally singular plane, with factorizations
into symmetries for the transformation and its inverse. -/
theorem eichler_word (v w : Vector F) (hv : form v = 0) (hw : form w = 0)
    (hvw : pairing F v w = 0) :
    ∃ p : Vector F ≃ₗ[F] Vector F, SymmetryWord p.toEquiv ∧ SymmetryWord p.symm.toEquiv ∧
      (∀ x, form (p x) = form x) ∧ ∀ x, p x = x + pairing F w x • v - pairing F v x • w := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e⟩ := eichler_four_symmetries v w hv hw hvw
  let p := (((unitSymmetry hd).trans (unitSymmetry hc)).trans (unitSymmetry hb)).trans
    (unitSymmetry ha)
  have A := unitSymmetry_isSymmetry ha
  have B := unitSymmetry_isSymmetry hb
  have C := unitSymmetry_isSymmetry hc
  have D := unitSymmetry_isSymmetry hd
  have f := SymmetryWord.cons A (.cons B (.cons C (.cons D .one)))
  have g := SymmetryWord.cons D (.cons C (.cons B (.cons A .one)))
  refine ⟨p, f, g, ?_, e⟩
  intro x
  exact (symmetry_form ha _).trans <| (symmetry_form hb _).trans <|
    (symmetry_form hc _).trans (symmetry_form hd x)

end Doro.D4
