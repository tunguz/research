import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Two embeddings of a transcendental multiplier

Two fields with distinguished transcendental elements can be embedded into
one field with those elements identified. Shifting one element by a square
root of `-1` imposes a rational polynomial relation on the two images that
precludes both images being rational.
-/

namespace Turns.Rational

open Polynomial TensorProduct

universe u

/-- Identify two transcendental elements in a common field by tensoring over
the polynomial ring and passing to a maximal ideal. -/
private theorem identify {A B : Type u} [Field A] [Field B] [CharZero A] [CharZero B]
    (a : A) (b : B) (ha : Transcendental ℚ a) (hb : Transcendental ℚ b) :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (f : A →ₐ[ℚ] L) (g : B →ₐ[ℚ] L),
      f a = g b := by
  let : Algebra ℚ[X] A := (aeval (R := ℚ) a).toRingHom.toAlgebra
  let : Algebra ℚ[X] B := (aeval (R := ℚ) b).toRingHom.toAlgebra
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ[X] A B
    (transcendental_iff_injective.mp ha) (transcendental_iff_injective.mp hb)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (A ⊗[ℚ[X]] B)
  let := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ ℚ[X] M
  let f : A →ₐ[ℚ[X]] _ := q.comp Algebra.TensorProduct.includeLeft
  let g : B →ₐ[ℚ[X]] _ := q.comp Algebra.TensorProduct.includeRight
  have := charZero_of_injective_ringHom f.toRingHom.injective
  refine ⟨_, inferInstance, inferInstance, f.toRingHom.toRatAlgHom,
    g.toRingHom.toRatAlgHom, ?_⟩
  have h := (f.commutes X).trans (g.commutes X).symm
  change f (aeval (R := ℚ) a X) = g (aeval (R := ℚ) b X) at h
  rwa [aeval_X, aeval_X] at h

/-- The two images of a transcendental element can differ by a square
root of `-1`. -/
theorem twist {A : Type u} [Field A] [CharZero A] (x : A) (hx : Transcendental ℚ x) :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (f g : A →ₐ[ℚ] L),
      (f x - g x)^2 + 1 = 0 := by
  let B := AlgebraicClosure A
  let j : A →ₐ[ℚ] B := (algebraMap A B).toRatAlgHom
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : B) zero_lt_two
  have hi' : IsIntegral ℚ i := IsIntegral.of_pow zero_lt_two (by rw [hi]; exact isIntegral_one.neg)
  have hy : Transcendental ℚ (j x + i) := by
    intro h
    have ha := (h.isIntegral.sub hi').isAlgebraic
    rw [add_sub_cancel_right] at ha
    obtain ⟨p, hp, he⟩ := ha
    rw [aeval_algHom_apply, map_eq_zero_iff j j.injective] at he
    exact hx ⟨p, hp, he⟩
  obtain ⟨L, hL, h₀, f, g, h⟩ := identify x (j x + i) hx hy
  refine ⟨L, hL, h₀, f, g.comp j, ?_⟩
  rw [h, map_add, AlgHom.comp_apply, add_sub_cancel_left, ← map_pow, hi, map_neg, map_one,
    neg_add_cancel]

end Turns.Rational
