import Turns.ReversalWalkTensorMap
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Perturbations of the straight determinant at fixed precision

The coefficient-wise nilpotent reduction is used on eight invariants.
Mapping to the reduced quotient of the entire series ring converts
these finitely many equations into nilpotence of one series.
-/
noncomputable section
namespace Turns.CycleBoth
open Walk (Laurent Site)
open ReversalTensor
open PowerSeries

variable {R : Type*} [CommRing R]

def straightSeries (a d : R) : (Laurent R)⟦X⟧ :=
  straightProduct (ReversalTensor.scalar a) (ReversalTensor.scalar d) (weight true) (weight false)

theorem map_straightSeries {B : Type*} [CommRing B] (π : R →+* B) (a d : R) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site π) (straightSeries a d) =
      straightSeries (π a) (π d) := by
  simp only [straightSeries, straightProduct, straight, map_prod, map_mul, map_add, map_sub,
    map_one, map_pow, map_scalar, map_weight]

private theorem isStraight_push {K B : Type*} [CommRing K] [CommRing B]
    (ρ : R →+* K) (r : Fin 8 → R) (hs : IsStraight (ρ ∘ r))
    (π : R →+* B) (hπ : ∀ x, ρ x = 0 → π x = 0) : IsStraight (π ∘ r) := by
  have he {x y : R} (h : ρ x = ρ y) : π x = π y := by
    rw [← sub_eq_zero, ← map_sub]
    exact hπ _ (by rw [map_sub, h, sub_self])
  simp only [IsStraight, Function.comp_apply] at hs ⊢
  obtain ⟨h₁,h₄,h₅,h₇,h₆,hh⟩ := hs
  refine ⟨hπ _ h₁,hπ _ h₄,hπ _ h₅,hπ _ h₇,?_,?_⟩
  · rw [← map_mul]
    exact he (by rw [map_mul,h₆])
  rcases hh with h | h
  · exact Or.inl (hπ _ h)
  · right
    have he' := he (x := 4 * r 3) (y := r 0 ^ 2 - 4 * r 2 ^ 2) (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat]
      exact h)
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat] at he'
    exact he'

theorem isStraight_reduce {K : Type*} [Field K] (ρ : R →+* K) (r : Fin 8 → R)
    (hs : IsStraight (ρ ∘ r)) {B : Type*} [CommRing B] (π : R →+* B)
    (hπ : ∀ x, ρ x = 0 → IsNilpotent (π x)) :
    IsStraight ((Ideal.Quotient.mk (nilradical B)) ∘ (π ∘ r)) := by
  refine isStraight_push ρ r hs ((Ideal.Quotient.mk (nilradical B)).comp π) ?_
  intro x hx
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  exact hπ x hx

/-- A single nilpotence exponent works at all orders, without a bound
on the nilpotency indices of arbitrary elements of the base ring. -/
theorem perturb_nil (r : Fin 8 → R)
    (hs : IsStraight ((Ideal.Quotient.mk (nilradical R)) ∘ r)) :
    IsNilpotent (series (restore r) - straightSeries (r 0) (r 3)) := by
  let S := (Laurent R)⟦X⟧
  let φ := Ideal.Quotient.mk (nilradical S)
  have ht : IsStraight ((φ.comp ReversalTensor.scalar) ∘ r) := by
    apply isStraight_push _ _ hs
    intro x hx
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical] at hx
    rw [RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (hx.map ReversalTensor.scalar))
  rw [← mem_nilradical, ← Ideal.Quotient.eq]
  change φ (series (restore r)) = φ (straightSeries (r 0) (r 3))
  rw [series, map_restore, map_invariant, map_restore]
  have hmul (i : Fin 3) :
      (φ ∘ weight true) i * (φ ∘ weight false) i = φ (X ^ 2) := by
    rw [Function.comp_apply, Function.comp_apply, ← map_mul, weight_mul]
  have hz : φ ∘ (weight true + weight false) =
      (φ ∘ weight true) + (φ ∘ weight false) := by
    funext i
    exact map_add _ _ _
  rw [hz]
  refine (straight_tensor ht _ _ _ hmul).trans ?_
  · simp only [straightSeries, straightProduct, straight, Function.comp_apply, RingHom.comp_apply,
      map_prod, map_mul, map_add, map_sub, map_one, map_pow]

end Turns.CycleBoth
