import Turns.ReversalMixedRoots

/-!
# Implicit uniqueness at the mixed pole

Evaluated bivariate series may be represented by different polynomials
at each precision. The residue of the linear part controls divided
differences between any two points in the small disc. This gives actual
uniqueness of the two parameters over the coefficient ring.
-/

noncomputable section
namespace Turns.ReversalMixed
open Polynomial

variable {R k : Type*} [CommRing R] [CommRing k]

def value (p : R[X][X]) (x y : R) := (p.eval (C y)).eval x

theorem value_swap (p : R[X][X]) (x y : R) :
    value p x y = (p.map (evalRingHom x)).eval y := by
  have h := eval_map_apply (p := p) (evalRingHom x) (C y)
  simpa [value] using h.symm

/-- Slopes in the two variables, with exact residues. -/
theorem jacobian_row (φ : R →+* k) (p : R[X][X]) {x y a b : R}
    (hx : φ x = 0) (hy : φ y = 0) (ha : φ a = 0) (hb : φ b = 0) :
    ∃ r s : R, value p x y - value p a b = (x-a)*r + (y-b)*s ∧
      φ r = φ ((p.coeff 0).coeff 1) ∧ φ s = φ ((p.coeff 1).coeff 0) := by
  refine ⟨(slope (p.eval (C y)) a).eval x,
    (slope (p.map (evalRingHom a)) b).eval y, ?_, ?_, ?_⟩
  · rw [← slope_eq, ← slope_eq, ← value_swap, ← value_swap, ← show
      value p a y = (p.eval (C y)).eval a from rfl,
      ← show value p x y = (p.eval (C y)).eval x from rfl]
    ring
  · rw [eval_res φ _ hx, slope_res φ _ ha]
    have h := eval_map_apply (p := p) (mapRingHom φ) (C y)
    simp only [coe_mapRingHom, map_C, hy, map_zero, ← coeff_zero_eq_eval_zero, coeff_map] at h
    simpa only [coeff_map] using (congrArg (fun z : k[X] => z.coeff 1) h).symm
  · rw [eval_res φ _ hy, slope_res φ _ hb, coeff_map]
    exact eval_res φ _ ha

def jac (p q : R[X][X]) :=
  (p.coeff 0).coeff 1 * (q.coeff 1).coeff 0 -
  (p.coeff 1).coeff 0 * (q.coeff 0).coeff 1

/-- Two pairs vanish at all precisions with the same invertible
linear part. The polynomials and their higher coefficients need not
be fixed across precisions. -/
def SameSystem (φ : R →+* k) (I : Ideal R) (x y a b : R) : Prop :=
  ∀ n : ℕ, ∃ p q : R[X][X], φ (jac p q) ≠ 0 ∧
    value p x y ∈ I^n ∧ value q x y ∈ I^n ∧
    value p a b ∈ I^n ∧ value q a b ∈ I^n

theorem jacobian_unique {I : Ideal R} [IsHausdorff I R] (φ : R →+* k)
    (hu : ∀ x, φ x ≠ 0 → IsUnit x) {x y a b : R} (hx : φ x = 0)
    (hy : φ y = 0) (ha : φ a = 0) (hb : φ b = 0) (h : SameSystem φ I x y a b) :
    x = a ∧ y = b := by
  have both (n : ℕ) : x-a ∈ I^n ∧ y-b ∈ I^n := by
    obtain ⟨p,q,hJ,px,qx,pa,qa⟩ := h n
    obtain ⟨r,s,h₁,hr,hs⟩ := jacobian_row φ p hx hy ha hb
    obtain ⟨u,v,h₂,hu',hv⟩ := jacobian_row φ q hx hy ha hb
    have hdet : IsUnit (r*v-s*u) := by
      apply hu
      rw [map_sub, map_mul, hr, hv, map_mul, hs, hu']
      simpa only [jac, map_sub, map_mul] using hJ
    have a₁ := (I^n).sub_mem px pa
    have a₂ := (I^n).sub_mem qx qa
    rw [h₁] at a₁
    rw [h₂] at a₂
    constructor
    · apply cancel_factor hdet
      rw [show (x-a)*(r*v-s*u) = ((x-a)*r+(y-b)*s)*v - ((x-a)*u+(y-b)*v)*s by ring]
      exact (I^n).sub_mem ((I^n).mul_mem_right _ a₁) ((I^n).mul_mem_right _ a₂)
    · apply cancel_factor hdet
      rw [show (y-b)*(r*v-s*u) = ((x-a)*u+(y-b)*v)*r - ((x-a)*r+(y-b)*s)*u by ring]
      exact (I^n).sub_mem ((I^n).mul_mem_right _ a₂) ((I^n).mul_mem_right _ a₁)
  exact ⟨sub_eq_zero.mp (separated (I := I) fun n => (both n).1),
    sub_eq_zero.mp (separated (I := I) fun n => (both n).2)⟩

end Turns.ReversalMixed
