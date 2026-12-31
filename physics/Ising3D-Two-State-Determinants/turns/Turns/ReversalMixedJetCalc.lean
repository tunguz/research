import Turns.ReversalMixedInitial

/-!
# The order-two term at the mixed pole

In the quotient computation X stands for W/τ. In the residue calculation
X stands for B-1. The two calculations use distinct polynomial rings,
over the original coefficient ring and over the residue field respectively.
-/
noncomputable section
namespace Turns.ReversalMixed
open Polynomial

section Quotient
variable {R : Type*} [CommRing R]

/-- The polynomial jet of the negative quotient, with B and Q unscaled. -/
def phaseJet (B Q : R) : R[X] :=
  C (-2) + C (B*(2*B-1-Q))*X + C (-B^3*(2*B-1-Q))*X^2

theorem phase_cleared (B Q : R) :
    X^3 ∣ (-1-C (B^2)*X)*phaseJet B Q + (-2-C (B*(1+Q))*X) := by
  refine ⟨C (B^5*(2*B-1-Q)), ?_⟩
  simp only [phaseJet,map_neg,map_mul,map_pow,map_sub,map_add,map_one,map_ofNat]
  ring

theorem phase_coeff (B Q : R) : (phaseJet B Q).coeff 2 = -B^3*(2*B-1-Q) := by
  rw [phaseJet, coeff_add, coeff_add, coeff_mul_X _ 1, coeff_C, coeff_C, coeff_C_mul_X_pow]
  simp

/-- Every jet satisfying the cleared equation has this same second
coefficient. Induction at orders zero and one uses the unit constant -1. -/
theorem phase_exact (B Q : R) (f : R[X])
    (hf : X^3 ∣ (-1-C (B^2)*X)*f + (-2-C (B*(1+Q))*X)) :
    f.coeff 2 = -B^3*(2*B-1-Q) := by
  let d := f - phaseJet B Q
  have h : X^3 ∣ (-1-C (B^2)*X)*d := by
    simpa only [d, mul_sub, add_sub_add_right_eq_sub] using dvd_sub hf (phase_cleared B Q)
  have hm : (-1-C (B^2)*X)*d = -d - C (B^2)*d*X := by ring
  rw [hm,X_pow_dvd_iff] at h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  rw [coeff_sub, coeff_neg, coeff_mul_X_zero, sub_zero, neg_eq_zero] at h0
  rw [coeff_sub, coeff_neg, coeff_mul_X _ 0, coeff_C_mul,h0,mul_zero,sub_zero,neg_eq_zero] at h1
  rw [coeff_sub, coeff_neg, coeff_mul_X _ 1, coeff_C_mul,h1,mul_zero,sub_zero,neg_eq_zero] at h2
  rw [show d = f - phaseJet B Q from rfl, coeff_sub,phase_coeff,sub_eq_zero] at h2
  exact h2

/-- Two independent inactive phases, each in the form z+r/z. -/
def phaseSum (r : R) : AddMonoidAlgebra R (ℤ × ℤ) :=
  AddMonoidAlgebra.single (1,0) 1 + AddMonoidAlgebra.single (-1,0) r +
  AddMonoidAlgebra.single (0,1) 1 + AddMonoidAlgebra.single (0,-1) r

theorem inactive_second (r : R) : ((phaseSum r)^2).coeff 0 = 4*r := by
  simp only [phaseSum, pow_two, mul_add, add_mul, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  norm_num
  ring

end Quotient

section Residue
variable {k : Type*} [Field k]

theorem order_seed_value :
    (-4*(1+X)^3*(2*(1+X)-1-(1+(2*X-X^2))) : k[X]).coeff 2 = -4 := by
  rw [show (2*(1+X)-1-(1+(2*X-X^2)) : k[X]) = X^2 by ring]
  rw [coeff_mul_X_pow _ 2 0, coeff_zero_eq_eval_zero]
  simp

variable [CharP k 3]

theorem seed_solved : X^3 ∣ ((2+X)*(2*X-X^2) - X : k[X]) := by
  have h : (3 : k[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R := k)) (char_three (k := k))
  refine ⟨-1,?_⟩
  linear_combination X*h

theorem moving_seed : X^3 ∣ ((1+(1+X))*(1+(2*X-X^2)) - 2*(1+X) : k[X]) := by
  convert seed_solved (k := k) using 1
  ring

theorem order_seed :
    (-4*(1+X)^3*(2*(1+X)-1-(1+(2*X-X^2))) : k[X]).coeff 2 ≠ 0 := by
  rw [order_seed_value, neg_ne_zero, show (4:k) = 2^2 by ring]
  exact pow_ne_zero _ unit_two

end Residue
end Turns.ReversalMixed
