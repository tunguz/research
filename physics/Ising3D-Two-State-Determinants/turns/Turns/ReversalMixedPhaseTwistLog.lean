import Turns.ReversalMixedPhaseTwistValue
import Turns.ReversalProjectionFaceLog
import Turns.ReversalMixedPhaseInactive

/-!
# Exact first logarithmic coefficient with a moving inactive phase

After transposition in the active and thermal variables, the quotient
is linear in the active variable. Its two coefficients are polynomials
of degree at most one in the inactive phase deviation. No inversion of
a nonunit or truncation of a logarithm is needed here.
-/
noncomputable section
namespace Turns.Projection.Jet.FaceTwist
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree
open Turns.ReversalMixed.Phase

variable {R k : Type*} [CommRing R] [CommRing k] (m : FaceTwist k) (φ : R →+* k)
  (D : Input R) (w : k)

def num (B P E Q y w : R) : R :=
  P*y - 2*E*y^2 + y^2*(E-P-B*Q+E*(1-B)*y)*w

theorem moving (B P E Q y u w U V : R)
    (h : U = 1-w ∧ V = 1 ∨ U = 1 ∧ V = 1-w) :
    scaled 1 B P E Q y 0 ![0,U,V] ![u,0,0] =
      1-y + c B y*w + num B P E Q y w*u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [scaled,c,num] <;> ring

theorem transposed_form (hm : m.U.val = 1-w ∧ m.V.val = 1 ∨ m.U.val = 1 ∧ m.V.val = 1-w)
    (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) (hM : φ D.M = 1) :
    transpose k (m.push φ D.quotient) =
      C (1-X+c (C (φ D.B)) X * C w) +
      C (num (C (φ D.B)) (C (φ D.p)) (C (φ D.E)) (C (φ D.q)) X (C w))*X := by
  have h : (C (C m.U.val) : k⟦X⟧⟦X⟧) = 1-C (C w) ∧ C (C m.V.val) = 1 ∨
      C (C m.U.val) = 1 ∧ C (C m.V.val) = 1-C (C w) := by
    rcases hm with ⟨hu,hv⟩|⟨hu,hv⟩ <;> simp [hu,hv]
  rw [m.push_quotient φ D ha hr hl,hM]
  have e := moving (C (C (φ D.B))) (C (C (φ D.p))) (C (C (φ D.E)))
    (C (C (φ D.q))) (C X) X (C (C w)) _ _ h
  simp [scaled,point,slope,Face.transpose_CC,Face.transpose_CX,Face.transpose_X,num,c] at e ⊢
  exact e

variable [Algebra ℚ R] [Algebra ℚ k]

def faceLog : k⟦X⟧⟦X⟧ := transpose k (m.push φ (logOf D.quotient))

theorem first (hm : m.U.val = 1-w ∧ m.V.val = 1 ∨ m.U.val = 1 ∧ m.V.val = 1-w)
    (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) (hM : φ D.M = 1) :
    coeff 1 (m.faceLog φ D) * (1-X+c (C (φ D.B)) X * C w) =
      C (φ D.p)*X - 2*C (φ D.E)*X^2 +
      X^2*(C (φ D.E)-C (φ D.p)-C (φ D.B)*C (φ D.q)+C (φ D.E)*(1-C (φ D.B))*X)*C w := by
  have h := (Face.rows (Face.transpose_derivative (m.push φ D.quotient) (m.push_constant φ D.quotient_constant))).1
  rw [m.transposed_form φ D w hm ha hr hl hM] at h
  rw [faceLog,m.push_log φ D.quotient_good D.quotient_constant]
  simpa [num,coeff_C,coeff_C_mul,coeff_X] using h

theorem first_left (φ : R →+* k⟦X⟧) (D : Input R)
    (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) (hM : φ D.M = 1) :
    coeff 1 ((left k).faceLog φ D) * (1-X+c (C (φ D.B)) X * C X) =
      C (φ D.p)*X - 2*C (φ D.E)*X^2 +
      X^2*(C (φ D.E)-C (φ D.p)-C (φ D.B)*C (φ D.q)+C (φ D.E)*(1-C (φ D.B))*X)*C X := by
  exact (left k).first φ D X (Or.inl ⟨rfl,rfl⟩) ha hr hl hM

theorem first_right (φ : R →+* k⟦X⟧) (D : Input R)
    (ha : φ D.a₀ = 0) (hr : φ D.ρ = 0) (hl : φ D.ℓ = 0) (hM : φ D.M = 1) :
    coeff 1 ((right k).faceLog φ D) * (1-X+c (C (φ D.B)) X * C X) =
      C (φ D.p)*X - 2*C (φ D.E)*X^2 +
      X^2*(C (φ D.E)-C (φ D.p)-C (φ D.B)*C (φ D.q)+C (φ D.E)*(1-C (φ D.B))*X)*C X := by
  exact (right k).first φ D X (Or.inr ⟨rfl,rfl⟩) ha hr hl hM

end Turns.Projection.Jet.FaceTwist
