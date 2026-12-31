import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-!
# Counting roots on the mixed disc by finite precision

A power series with unit quadratic coefficient has at most two distinct
roots in the maximal ideal. We use two polynomial divisions at each
precision. No division by the root separation is permitted. In the
application the separation is divisible by three.
-/

noncomputable section
namespace Turns.ReversalMixed
open Polynomial

variable {R k : Type*} [CommRing R] [CommRing k]

theorem cancel_factor {I : Ideal R} {a b : R} (hu : IsUnit b) (h : a*b ∈ I) : a ∈ I := by
  obtain ⟨u,rfl⟩ := hu
  simpa [mul_assoc] using I.mul_mem_right (↑u⁻¹ : R) h

theorem separated {I : Ideal R} [IsHausdorff I R] {x : R} (h : ∀ n : ℕ, x ∈ I^n) :
    x = 0 := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  have hn : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) 0 := by
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h n
  simpa using! hn

def slope (p : R[X]) (a : R) := p /ₘ (X - C a)

theorem slope_eq (p : R[X]) (a x : R) :
    p.eval x - p.eval a = (x-a) * (slope p a).eval x := by
  have h := modByMonic_add_div p (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  simpa only [slope, eval_add, eval_C, eval_mul, eval_sub, eval_X] using congrArg (eval x) h.symm

theorem slope_res (φ : R →+* k) (p : R[X]) {a : R} (ha : φ a = 0) (i : ℕ) :
    φ ((slope p a).coeff i) = φ (p.coeff (i+1)) := by
  rw [slope, coeff_divByMonic_X_sub_C_rec, map_add, map_mul, ha, zero_mul, add_zero]

theorem eval_res (φ : R →+* k) (p : R[X]) {x : R} (hx : φ x = 0) :
    φ (p.eval x) = φ (p.coeff 0) := by
  rw [← eval_map_apply, hx, ← coeff_zero_eq_eval_zero, coeff_map]

/-- A unit second divided difference forces the Vandermonde product to
vanish at the same precision, even for non-coprime differences. -/
theorem vdM (φ : R →+* k) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (J : Ideal R) (a b x : R) (ha : φ a = 0) (hb : φ b = 0) (hx : φ x = 0)
    (p : R[X]) (hp : φ (p.coeff 2) ≠ 0)
    (pa : p.eval a ∈ J) (pb : p.eval b ∈ J) (px : p.eval x ∈ J) :
    (b-a)*(x-a)*(x-b) ∈ J := by
  have hs : IsUnit ((slope (slope p a) b).eval x) := by
    apply hu
    rw [eval_res φ _ hx, slope_res φ _ hb, slope_res φ _ ha]
    exact hp
  apply cancel_factor hs
  have he : (b-a)*(x-a)*(x-b) * (slope (slope p a) b).eval x =
      (b-a) * (p.eval x - p.eval a) - (x-a) * (p.eval b - p.eval a) := by
    rw [slope_eq p a x, slope_eq p a b,
      show (b-a)*(x-a)*(x-b) * (slope (slope p a) b).eval x =
        (b-a)*(x-a)*((x-b) * (slope (slope p a) b).eval x) by ring,
      ← slope_eq]
    ring
  rw [he]
  exact J.sub_mem (J.mul_mem_left _ (J.sub_mem px pa)) (J.mul_mem_left _ (J.sub_mem pb pa))

/-- Vanishing on evaluation, interpreted coefficientwise at all precisions. -/
def Vanishes (I : Ideal R) (f : PowerSeries R) (x : R) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ d ≥ N, (PowerSeries.trunc d f).eval x ∈ I^n

theorem two_roots [IsDomain R] {I : Ideal R} [IsHausdorff I R]
    (φ : R →+* k) (hu : ∀ x, φ x ≠ 0 → IsUnit x)
    (a b x : R) (ha : φ a = 0) (hb : φ b = 0) (hx : φ x = 0) (hd : b ≠ a)
    (f : PowerSeries R) (hf : φ (PowerSeries.coeff 2 f) ≠ 0)
    (pa : Vanishes I f a) (pb : Vanishes I f b) (px : Vanishes I f x) :
    x = a ∨ x = b := by
  have h : (b-a)*(x-a)*(x-b) = 0 := by
    apply separated (I := I)
    intro n
    obtain ⟨n₁,h₁⟩ := pa n
    obtain ⟨n₂,h₂⟩ := pb n
    obtain ⟨n₃,h₃⟩ := px n
    let d := n₁+n₂+n₃+3
    apply vdM φ hu _ a b x ha hb hx (PowerSeries.trunc d f) _
      (h₁ d (by unfold d; omega)) (h₂ d (by unfold d; omega)) (h₃ d (by unfold d; omega))
    rwa [PowerSeries.coeff_trunc, ite_eq_left (by unfold d; omega : 2 < d)]
  simpa [mul_eq_zero, sub_eq_zero, hd] using h

end Turns.ReversalMixed
