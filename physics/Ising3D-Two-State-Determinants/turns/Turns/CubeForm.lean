import Turns.Cube
import Turns.Centralizer
import Turns.Spin

/-!
# Equivariant turns in a Pauli basis

The ordered pair of positive rays 0 and 1 determines the four complex turn
coefficients. Rotation transports the same coefficients to all other pairs.
An invariant block is scalar, as averaging the four choices of signs leaves
only the identity coefficient.
-/

namespace Turns.Cube

open Turns.Centralizer Complex

/-- Expand an arbitrary block at the reference pair of positive rays. -/
theorem reference_turn (X : Mat) :
    ∃ b x y w : ℂ, X = Spin.turn b x y w (0, true) (1, true) := by
  refine ⟨(X 0 0 + X 1 1) / 2, I * (X 0 1 + X 1 0) / 2,
    (X 1 0 - X 0 1) / 2, I * (X 0 0 - X 1 1) / 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Spin.turn, Spin.U, Spin.axis, Matrix.one_fin_two] <;>
    ring_nf <;> simp [I_sq] <;> ring

variable (R : G → GL₂)
  (hu : ∀ g u, (R g : Mat) * Spin.U u = Spin.U (rotate g u) * (R g : Mat))

include hu in
theorem intertwine_turn (g : G) (u v : Ray) (b x y w : ℂ) :
    (R g : Mat) * Spin.turn b x y w u v =
      Spin.turn b x y w (rotate g u) (rotate g v) * (R g : Mat) := by
  simp only [Spin.turn, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, one_mul, ← mul_assoc, hu]
  rw [mul_assoc, hu, mul_assoc]

include hu in
theorem spin_equivariant (B : Ray → Ray → Mat)
    (hb : ∀ (g : G) (u v : Ray), u.1 ≠ v.1 →
      (R g : Mat) * B u v = B (rotate g u) (rotate g v) * (R g : Mat)) :
    ∃ b x y w : ℂ, ∀ u v : Ray, u.1 ≠ v.1 → B u v = Spin.turn b x y w u v := by
  obtain ⟨b, x, y, w, h⟩ := reference_turn (B (0, true) (1, true))
  refine ⟨b, x, y, w, ?_⟩
  intro u v huv
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ :=
    rotate_existsUnique (u := (0, true)) (v := (1, true)) (by decide) huv
  have ht := hb g (0, true) (1, true) (by decide)
  rw [h, intertwine_turn R hu, hg, hg'] at ht
  exact (R g).mul_left_inj.mp ht.symm

include hu in
theorem spin_invariant (X : Mat) (hx : ∀ g, (R g : Mat) * X = X * (R g : Mat)) :
    ∃ z : ℂ, X = z • (1 : Mat) := by
  obtain ⟨b, x, y, w, h⟩ :=
    spin_equivariant R hu (fun _ _ => X) (fun g _ _ _ => hx g)
  refine ⟨b, ?_⟩
  calc
    X = (1 / 4 : ℂ) • (X + X + X + X) := by module
    _ = b • (1 : Mat) := by
      have ht (s t : Bool) : X = Spin.turn b x y w (0, s) (1, t) :=
        h (0, s) (1, t) (show (0 : Fin 3) ≠ 1 by decide)
      nth_rw 1 [ht true true]
      nth_rw 1 [ht true false]
      nth_rw 1 [ht false true]
      rw [ht false false]
      simp [Spin.turn, Spin.U]
      module

/-- Once the lifts rotate the Pauli generators, the straight and reversal
blocks are scalar and one quadruple of coefficients describes every turn. -/
theorem spin_form (A C : Mat) (B : Ray → Ray → Mat) (R : G → GL₂)
    (ha : ∀ g, (R g : Mat) * A = A * (R g : Mat))
    (hc : ∀ g, (R g : Mat) * C = C * (R g : Mat))
    (hb : ∀ (g : G) (u v : Ray), u.1 ≠ v.1 →
      (R g : Mat) * B u v = B (rotate g u) (rotate g v) * (R g : Mat))
    (hu : ∀ g u, (R g : Mat) * Spin.U u = Spin.U (rotate g u) * (R g : Mat)) :
    ∃ a c b x y w : ℂ, A = a • (1 : Mat) ∧ C = c • (1 : Mat) ∧
      ∀ u v : Ray, u.1 ≠ v.1 → B u v = Spin.turn b x y w u v := by
  obtain ⟨a, hA⟩ := spin_invariant R hu A ha
  obtain ⟨c, hC⟩ := spin_invariant R hu C hc
  obtain ⟨b, x, y, w, hB⟩ := spin_equivariant R hu B hb
  exact ⟨a, c, b, x, y, w, hA, hC, hB⟩

end Turns.Cube
