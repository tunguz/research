import Turns.ReversalMixedWeighted

/-! # The moving coefficients reconstructed in the valuation ring

The reciprocal pole d/a is a unit, so its first two Taylor coefficients
determine both amplitudes over the integral ring. The recurrence determines
all later coefficients without any division by the index.
-/

noncomputable section
namespace Turns.ReversalMixed.QPower
open Reversal.Poles PowerSeries

private theorem solve {R : Type*} [CommRing R] [IsDomain R] {a d : R}
    (ha : IsUnit a) (hd : IsUnit d) (S : ℕ → R)
    (hrec : ∀ n : ℕ, a^2*S (n+2) - 2*a*d*S (n+1) + d^2*S n = 0) :
    ∃ u v c : R, ∀ n, S n = coeff n (moving u v c) := by
  obtain ⟨x,hx⟩ := isUnit_iff_exists_inv.mp ha
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hd
  let c := d*x
  let w := a*y
  let u := 2*S 0-w*S 1
  let v := w*S 1-S 0
  have hc : a*c = d := by rw [show a*c = d*(a*x) by unfold c; ring, hx, mul_one]
  have hw : c*w = 1 := by
    unfold w
    rw [← mul_assoc,mul_comm c, hc, hy]
  refine ⟨u,v,c,fun n => ?_⟩
  rw [moving_coeff]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,u,v]
    ring
  | one =>
    rw [Nat.cast_one,pow_one]
    unfold u v
    linear_combination -S 1*hw
  | more n h₀ h₁ =>
    have H := hrec n
    rw [h₀,h₁,← hc] at H
    rw [Nat.cast_add,Nat.cast_ofNat]
    rw [Nat.cast_add,Nat.cast_one] at H
    apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne_zero)
    linear_combination H

theorem seq {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {a d : integers K} (ha : IsUnit a) (hd : IsUnit d) (S : ℕ → K)
    (hs : ∀ n, ‖S n‖ ≤ 1)
    (hrec : ∀ n : ℕ, (a:K)^2*S (n+2) - 2*(a:K)*(d:K)*S (n+1) + (d:K)^2*S n = 0) :
    ∃ u v c : integers K, ∀ n, S n = (integers K).subtype (coeff n (moving u v c)) := by
  let s : ℕ → integers K := fun n => ⟨S n, hs n⟩
  have H (n : ℕ) : a^2*s (n+2) - 2*a*d*s (n+1) + d^2*s n = 0 := by
    apply (integers K).subtype_injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    exact hrec n
  obtain ⟨u,v,c,h⟩ := solve ha hd s H
  exact ⟨u,v,c,fun n => congrArg (integers K).subtype (h n)⟩

end Turns.ReversalMixed.QPower
