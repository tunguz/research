import Turns.Centralizer
import Turns.Cube
import Turns.SpinPauli
import Turns.CentralizerGenerators

/-! # Projective spin action of the proper cubic rotations

The two generating quarter-turns act on the signed Pauli matrices by
conjugation. Their products therefore act on all six rays. Uniqueness
modulo scalars yields a projective representation of the rotation group.
-/

namespace Turns.Centralizer

open Matrix
open scoped MatrixGroups

local instance rayAction : MulAction Cube.G Cube.Ray where
  smul := Cube.rotate
  one_smul := Cube.rotate_one
  mul_smul := Cube.rotate_mul

/-- A matrix commuting with every signed Pauli matrix is scalar. -/
theorem scalar_of_spin {X : Mat} (h : ∀ u : Cube.Ray, X * Spin.U u = Spin.U u * X) :
    X ∈ Set.range (scalar (Fin 2)) := by
  have h₀ := congrArg (fun M : Mat => M 0 0) (h (0, true))
  have h₁ := congrArg (fun M : Mat => M 0 0) (h (1, true))
  have hd := congrArg (fun M : Mat => M 0 1) (h (1, true))
  simp [Spin.U, Spin.axis, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ hd
  have e : X 0 1 = X 1 0 := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rwa [mul_comm (X 1 0)]
  have hf : X 0 1 = 0 := by linear_combination (e + h₁) / 2
  refine ⟨X 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar_apply, hd, ← e, hf]

/-- Every proper rotation is implemented by one matrix on all six rays. -/
theorem spin_local (g : Cube.G) :
    ∃ R : GL₂, ∀ u : Cube.Ray,
      (R : Mat) * Spin.U u = Spin.U (Cube.rotate g u) * (R : Mat) := by
  refine generated (p := fun g => ∃ R, Implements Spin.U g R) lift_Q0 lift_Q2 ?_ g
  rintro _ _ ⟨R, hr⟩ ⟨S, hs⟩
  exact ⟨R * S, hr.mul hs⟩

/-- A projective class is determined exactly by its action on the signed Pauli matrices. -/
theorem spin_representation :
    ∃ κ : Cube.G →* PGL(2, ℂ), ∀ (g : Cube.G) (R : GL₂),
      ProjGenLinGroup.mk R = κ g ↔ ∀ u : Cube.Ray,
        (R : Mat) * Spin.U u = Spin.U (Cube.rotate g u) * (R : Mat) := by
  have hlocal : ∀ g : Cube.G, ∃ R, Implements Spin.U g R := spin_local
  obtain ⟨κ, hk⟩ := projective_action hlocal
  refine ⟨κ, fun g R => ⟨hk g R, fun hr => ?_⟩⟩
  obtain ⟨S, hs⟩ := ProjGenLinGroup.mk_surjective (κ g)
  change Implements Spin.U g R at hr
  have he : ProjGenLinGroup.mk R = ProjGenLinGroup.mk S :=
    projective_unique (B := Spin.U) (g := g) (R := R) (S := S)
      (fun _ => scalar_of_spin) hr (hk g S hs)
  exact he.trans hs

/-- Each coordinate half-turn is implemented by the corresponding Pauli generator. -/
theorem axis_flip (i : Fin 3) (u : Cube.Ray) :
    Spin.axis i * Spin.U u = Spin.U (Cube.rotate (Cube.flip i) u) * Spin.axis i := by
  rcases u with ⟨j, s⟩
  rw [Cube.rotate_flip]
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp [Spin.U, Spin.axis, Complex.I_mul_I]

/-- The spin action is faithful on the entire rotation group. -/
theorem spin_injective {κ : Cube.G →* PGL(2, ℂ)}
    (hκ : ∀ (g : Cube.G) (R : GL₂), ProjGenLinGroup.mk R = κ g ↔ ∀ u : Cube.Ray,
      (R : Mat) * Spin.U u = Spin.U (Cube.rotate g u) * (R : Mat)) :
    Function.Injective κ := by
  apply (Cube.injective_iff κ).mpr
  rcases Cube.restriction_dichotomy κ with hf | hv
  · exact hf
  have h := (hκ (Cube.flip 0) 1).mp
    ((map_one _).trans ((Cube.kill_flip_iff κ 0).mpr hv).symm) (1, true)
  have h' := congrArg (fun M : Mat => M 0 1) h
  norm_num [Cube.rotate_flip, Spin.U, Spin.axis] at h'

end Turns.Centralizer
