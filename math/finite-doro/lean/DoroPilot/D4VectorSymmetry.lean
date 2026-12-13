import DoroPilot.D4OrthogonalSquare

/-! # Symmetries of the split quadratic space in norm-one vectors -/

namespace Doro.D4

variable {F : Type*} [Field F]

theorem pairing_def (u v : Vector F) :
    pairing F u v = form (u + v) - form u - form v := rfl

theorem pairing_comm (u v : Vector F) : pairing F u v = pairing F v u := by
  rw [pairing_def, pairing_def, add_comm u]; abel

theorem pairing_self (u : Vector F) : pairing F u u = 2 * form u := by
  simp [pairing_def, form]; ring

theorem form_smul (a : F) (u : Vector F) : form (a • u) = a^2 * form u := by
  simp [form]; ring

theorem form_sub (u v : Vector F) : form (u - v) = form u + form v - pairing F u v := by
  simp [pairing_def, form]; ring

/-- Orthogonal symmetry when the vector has norm one. -/
def symmetry (u : Vector F) : Vector F →ₗ[F] Vector F :=
  LinearMap.id - (pairing F u).smulRight u

theorem symmetry_apply (u v : Vector F) :
    symmetry u v = v - pairing F u v • u := rfl

theorem symmetry_form {u : Vector F} (hu : form u = 1) (v : Vector F) :
    form (symmetry u v) = form v := by
  rw [symmetry_apply, form_sub, form_smul, map_smul, hu, pairing_comm v, smul_eq_mul]; ring

theorem symmetry_involutive {u : Vector F} (hu : form u = 1) :
    Function.Involutive (symmetry u) := by
  intro v
  rw [symmetry_apply, symmetry_apply, map_sub, map_smul, pairing_self, hu, smul_eq_mul,
    show pairing F u v - pairing F u v * (2 * 1) = -(pairing F u v) by ring, neg_smul]
  abel

theorem symmetry_base (v : Vector F) : symmetry base v = signedSwap F v := by
  rw [symmetry_apply, signedSwap_formula, pairing_comm, pairing_def]

end Doro.D4
