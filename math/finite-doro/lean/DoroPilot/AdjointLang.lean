import Mathlib

/-!
# Involutions in a graph-field coset from the Lang map

For an endomorphism τ of an ambient group, suppose the given subgroup
identifies with the fixed points of τ², and conjugation by the given
involution agrees there with τ. Surjectivity of the Lang map solves
conjugacy in the coset of that involution.
-/

namespace Doro

variable {G : Type*} [Group G]

/-- The fixed-point realization and the Lang surjectivity hypothesis.
For an adjoint algebraic group one takes the group of geometric points
and the relevant graph-field Frobenius. -/
def LangData (H : Subgroup G) (b : G) : Prop :=
  ∃ (A : Type) (_ : Group A) (τ : MulAut A) (i : H →* A),
    Function.Injective i ∧
    (∀ y, τ (τ y) = y ↔ y ∈ i.range) ∧
    (∀ x z : H, τ (i x) = i z ↔ b * x.val * b⁻¹ = z.val) ∧
    Function.Surjective (fun y => y⁻¹ * τ y)

/-- All involutions in the same coset are conjugate by the fixed-point group.
The Lang equation descends to that group because the cocycle has norm one. -/
theorem LangData.conjugate {H : Subgroup G} {b : G} (L : LangData H b)
    (hb : b*b = 1) (a : G) (ha : a*b⁻¹ ∈ H) (ha2 : a*a = 1) :
    ∃ c ∈ H, c*a*c⁻¹ = b := by
  obtain ⟨A, _, τ, i, _, fixed, acts, onto⟩ := L
  let h : H := ⟨a*b⁻¹, ha⟩
  have cocycle : τ (i h) = (i h)⁻¹ := by
    rw [← map_inv, acts]
    change b * (a*b⁻¹) * b⁻¹ = (a*b⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right ha2,
      inv_eq_of_mul_eq_one_right hb, mul_assoc b, mul_assoc a, hb, mul_one]
  obtain ⟨y, hy⟩ := onto (i h)
  have lang : τ y = y * i h := inv_mul_eq_iff_eq_mul.mp hy
  have descent : τ (τ y) = y := by
    rw [lang, map_mul, cocycle, lang, mul_inv_cancel_right]
  obtain ⟨c, hc⟩ := (fixed y).mp descent
  have e : b * c.val * b⁻¹ = (c*h).val := (acts c (c*h)).mp (by rw [map_mul, hc, lang])
  change b * c.val * b⁻¹ = c.val * (a*b⁻¹) at e
  refine ⟨c.val, c.property, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact mul_right_cancel (b := b⁻¹) (by rw [e, mul_assoc])

end Doro
