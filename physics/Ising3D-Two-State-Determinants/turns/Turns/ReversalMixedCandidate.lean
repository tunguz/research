import Turns.ReversalMixedFactors
import Turns.ReversalProjectionMomentsBridge

/-!
# The candidate branches inside the projected quotient

The grading marker t multiplies p, E, q together. Keeping it general permits
a formal branch with k varying in the grading variable. All identities hold
in the Laurent phase ring and after any ring homomorphism from it.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors

open Reversal.ProjectionMoments
open Reversal.ProjectionMoments.Input.Formula (scalar scalar_const)

variable {R U : Type*} [CommRing R] [CommRing U]

structure Law (D : Input R) (t : R) (j : Bool) (k h : R) : Prop where
  branch : Branch j k D.ρ (t*D.p) (t*D.q) D.B
  quad : 2*(t*D.E) = k*(k-1)
  half : 2*h = 1
  mass : D.M = 1

def hs (D : Input R) (t : R) :=
  D.ρ-(1+D.a₀)-2*D.p*t + 2*(1-D.a₀)*(D.p+2*D.ρ*D.E)*t

def fs (D : Input R) (t : R) :=
  D.ρ-(1+D.a₀)+D.B*(1+D.a₀)+D.ℓ-(2*D.p+2*D.q)*t +
    2*(1-D.a₀)*(D.p+D.q+D.ρ*D.E)*t

def a (k h : R) := h*k

def b (D : Input R) (k h : R) := h*(k-1)*(1-D.a₀)^2

variable {D : Input R} {t : R} {j : Bool} {k h : R}

theorem Law.h_forward (L : Law D t j k h) :
    1+(D.p+2*D.ρ*D.E)*t = 2*a k h := by
  unfold a
  linear_combination (L.branch.relations L.quad).1 - k*L.half

theorem Law.h_inverse (L : Law D t j k h) :
    (D.p+2*D.ρ*D.E)*t*(1-D.a₀)^2 = 2*b D k h := by
  unfold b
  linear_combination (1-D.a₀)^2 * (L.branch.relations L.quad).1 -
    (k-1)*(1-D.a₀)^2 * L.half

theorem Law.f_forward (L : Law D t j k h) :
    1-D.B+(D.p+D.q+D.ρ*D.E)*t = if j then 0 else 3*a k h := by
  have he := (L.branch.relations L.quad).2.2
  apply (IsUnit.of_mul_eq_one _ L.half).mul_left_cancel
  unfold a
  cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
  · linear_combination he - 3*k*L.half
  · linear_combination he

theorem Law.f_inverse (L : Law D t j k h) :
    (D.p+D.q+D.ρ*D.E)*t*(1-D.a₀)^2 = if j then 3*b D k h else 0 := by
  have he := (L.branch.relations L.quad).2.1
  apply (IsUnit.of_mul_eq_one _ L.half).mul_left_cancel
  unfold b
  cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
  · linear_combination (1-D.a₀)^2*he
  · linear_combination (1-D.a₀)^2*he - 3*(k-1)*(1-D.a₀)^2*L.half

theorem Law.cross (L : Law D t j k h) :
    t*D.E*(1-D.a₀)^2 = 2*a k h*b D k h := by
  apply (IsUnit.of_mul_eq_one _ L.half).mul_left_cancel
  unfold a b
  linear_combination (1-D.a₀)^2*L.quad - (2*h+1)*k*(k-1)*(1-D.a₀)^2*L.half

variable (ψ : Phases R →+* U) (y : U)

set_option maxHeartbeats 800000 in
theorem Law.formula_H (L : Law D t j k h) (i : Fin 3) :
    Input.Formula.H D ψ y (scalar ψ t) i =
      H (1+y*scalar ψ (hs D t)) (y*scalar ψ (a k h)) (y*scalar ψ (b D k h))
        (ψ (V i)) (ψ (W i)) := by
  have ha := congrArg (scalar ψ) L.h_forward
  have hb := congrArg (scalar ψ) L.h_inverse
  simp only [Input.Formula.H, Input.Formula.L, H, hs, Input.S, Input.w, L.mass, map_mul,
    map_pow, map_sub, map_add, map_one, map_ofNat, scalar_const] at ha hb ⊢
  rw [split_S (Input.Formula.inverse ψ i)]
  linear_combination y*ψ (V i)*ha + y*ψ (W i)*hb

set_option maxHeartbeats 800000 in
theorem Law.formula_F (L : Law D t j k h) (i : Fin 3) :
    Input.Formula.F D ψ y (scalar ψ t) i =
      (1+y*scalar ψ (fs D t)) +
        (if j then 3*(y*scalar ψ (b D k h))*ψ (W i)
          else 3*(y*scalar ψ (a k h))*ψ (V i)) := by
  have ha := congrArg (scalar ψ) L.f_forward
  have hb := congrArg (scalar ψ) L.f_inverse
  simp only [Input.Formula.F, Input.Formula.L, fs, Input.S, Input.w, L.mass, map_mul,
    map_pow, map_sub, map_add, map_one, map_ofNat, scalar_const] at ha hb ⊢
  rw [split_S (Input.Formula.inverse ψ i)]
  cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_zero, map_mul, map_ofNat]
    at ha hb ⊢ <;> linear_combination y*ψ (V i)*ha + y*ψ (W i)*hb

theorem Law.formula_pair (L : Law D t j k h) (i l : Fin 3) :
    Input.Formula.pairTerm D ψ y (scalar ψ t) i l =
      (2*(y*scalar ψ (a k h))*(y*scalar ψ (b D k h))) *
        channel (ψ (V i)) (ψ (W i)) (ψ (V l)) (ψ (W l)) := by
  have hab := congrArg (scalar ψ) L.cross
  simp only [Input.Formula.pairTerm, D.pair_identity, channel, map_mul, map_pow, map_sub,
    map_add, map_one, map_ofNat, scalar_const] at hab ⊢
  linear_combination y^2*(ψ (V i)*ψ (W l)+ψ (V l)*ψ (W i)-2)*hab

def pos (D : Input R) (t : R) (j : Bool) (k h : R) : U :=
  if j then factor₂ (1+y*scalar ψ (hs D t)) (1+y*scalar ψ (fs D t)) (y*scalar ψ (a k h))
      (ψ (V 0)) (ψ (V 1)) (ψ (V 2))
  else factor₁ (1+y*scalar ψ (fs D t)) (y*scalar ψ (a k h)) (ψ (V 0)) (ψ (V 1)) (ψ (V 2))

def neg (D : Input R) (t : R) (j : Bool) (k h : R) : U :=
  if j then factor₁ (1+y*scalar ψ (fs D t)) (y*scalar ψ (b D k h))
      (ψ (W 0)) (ψ (W 1)) (ψ (W 2))
  else factor₂ (1+y*scalar ψ (hs D t)) (1+y*scalar ψ (fs D t)) (y*scalar ψ (b D k h))
      (ψ (W 0)) (ψ (W 1)) (ψ (W 2))

private theorem distribute (x y z u v w h i j p q r d : U) :
    p*q*r + ((h-p)*q*r-d*channel x u y v*r) +
      ((i-q)*r*p-d*channel y v z w*p) + ((j-r)*p*q-d*channel z w x u*q) =
      projected x y z u v w h i j p q r d := by
  unfold projected
  ring

/-- Exact factorization of the actual input determinant, before taking logarithms. -/
theorem Law.split (L : Law D t j k h) :
    Input.Formula.value D ψ y (scalar ψ t) = pos ψ y D t j k h * neg ψ y D t j k h := by
  unfold Input.Formula.value Input.Formula.delta
  simp only [L.formula_H, L.formula_F, L.formula_pair]
  rw [distribute]
  cases j
  · exact factor_zero _ _ _ _ _ _ _ _ _ _ (Input.Formula.inverse ψ 0)
      (Input.Formula.inverse ψ 1) (Input.Formula.inverse ψ 2)
  · exact factor_one _ _ _ _ _ _ _ _ _ _ (Input.Formula.inverse ψ 0)
      (Input.Formula.inverse ψ 1) (Input.Formula.inverse ψ 2)

end Turns.ReversalMixed.CandidateFactors
