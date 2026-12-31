import Turns.CubeForm
import Turns.CentralizerCube
import Turns.Gauge

/-!
# The spinor normal form in the original coordinates

A single change of basis rotates the Pauli generators.  In that basis the
reference turn determines the other 23, and the straight and reverse blocks
are scalar even in the original coordinates.
-/

namespace Turns.Cube

open Centralizer
open Walk (rule Matches)

variable {A C : Mat} {B : Ray → Ray → Mat}

/-- One basis and six scalars suffice for the whole spinor family. -/
def SpinForm (A C : Mat) (B : Ray → Ray → Mat) : Prop :=
  ∃ (P : GL₂) (a c b x y w : ℂ),
    A = a • (1 : Mat) ∧ C = c • (1 : Mat) ∧
    ∀ u v : Ray, u.1 ≠ v.1 → inBasis P (B u v) = Spin.turn b x y w u v

private theorem scalar_in_basis {P : GL₂} {X : Mat} {a : ℂ}
    (h : inBasis P X = a • (1 : Mat)) : X = a • (1 : Mat) := by
  have ht := congrArg (inBasis P⁻¹) h
  simpa only [inBasis, inv_inv, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
    mul_one, Matrix.mul_smul, Matrix.smul_mul, one_mul] using ht

private theorem transport (P : GL₂) {R X Y : Mat} (h : R * X = Y * R) :
    inBasis P R * inBasis P X = inBasis P Y * inBasis P R := by
  simp only [inBasis, mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc R X, h, mul_assoc Y R]

theorem spin_form_of_basis (P : GL₂) (R : G → GL₂)
    (ha : ∀ g, ActsOn A C B g (R g))
    (hu : ∀ g u, inBasis P (R g : Mat) * Spin.U u =
      Spin.U (rotate g u) * inBasis P (R g : Mat)) :
    SpinForm A C B := by
  obtain ⟨a, c, b, x, y, w, hA, hC, hB⟩ := spin_form
    (inBasis P A) (inBasis P C) (fun u v => inBasis P (B u v)) (fun g => P⁻¹ * R g * P)
    (fun g => transport P (ha g).straight.eq)
    (fun g => transport P (ha g).reverse.eq)
    (fun g u v h => transport P ((ha g).turn u v h)) hu
  exact ⟨P, a, c, b, x, y, w, scalar_in_basis hA, scalar_in_basis hC, hB⟩

/-- The gauge is constant on the six rays.  The entries of B outside the
perpendicular pairs never enter the walk. -/
theorem SpinForm.rule_eq (h : SpinForm A C B) :
    ∃ (P : GL₂) (a c b x y w : ℂ),
      Walk.gauge (fun _ => P) (rule A C B) =
        rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w) := by
  obtain ⟨P, a, c, b, x, y, w, rfl, rfl, hB⟩ := h
  refine ⟨P, a, c, b, x, y, w, ?_⟩
  funext ⟨i, s⟩ ⟨j, t⟩
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;> simp [rule, Walk.gauge, Walk.rev]
  simp only [rule, Walk.gauge, Walk.rev, Prod.mk.injEq, hij, false_and, ite_false]
  exact hB (i, s) (j, t) hij

theorem SpinForm.matches {f : ℕ → ℚ} {l : ℂ}
    (h : SpinForm A C B) (hm : Matches f l (rule A C B)) :
    ∃ a c b x y w : ℂ,
      Matches f l (rule (a • (1 : Mat)) (c • (1 : Mat)) (Spin.turn b x y w)) := by
  obtain ⟨P, a, c, b, x, y, w, he⟩ := h.rule_eq
  exact ⟨a, c, b, x, y, w, he ▸ (Walk.matches_gauge_iff (fun _ => P) _ _ _).mpr hm⟩

end Turns.Cube
