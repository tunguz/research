import Turns.ReversalStraightTransfer

/-!
# Euler differentiation of the reflected Laurent polynomial

The identity X∂ₓ τʲ = j(τʲ − τʲ⁻¹) for τ = 1 − X is proved in the formal
series ring, including negative exponents. Comparing Laurent coefficients
after expansion uses injectivity of the reflection. In particular a term
with negative exponent cannot contribute to a nonnegative output power.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open scoped LaurentPolynomial PowerSeries
open LaurentPolynomial (C)
set_option maxHeartbeats 1200000
variable {K : Type*} [NormedField K]

private def tau (j : ℤ) : K⟦X⟧ := Decay.expand (LaurentPolynomial.T j)

private lemma tau_succ (j : ℤ) : tau (j+1) = (tau 1 : K⟦X⟧) * tau j := by
  rw [tau,tau,tau,LaurentPolynomial.T_add,map_mul,mul_comm]

private lemma tau_one : (tau 1 : K⟦X⟧) = 1 - PowerSeries.X := by
  rw [tau,Decay.expand,LaurentPolynomial.eval₂_T,zpow_one]
  rfl

private lemma tau_step (j : ℤ) :
    PowerSeries.derivative (tau (j+1)) + ((j+1:ℤ) : K⟦X⟧) * tau (j+1-1) =
      tau 1 * (PowerSeries.derivative (tau j) + (j:K⟦X⟧) * tau (j-1)) := by
  have hd : PowerSeries.derivative (tau 1 : K⟦X⟧) = -1 := by
    rw [tau_one,map_sub,PowerSeries.derivative_one,PowerSeries.derivative_X,zero_sub]
  have ht : (tau 1 : K⟦X⟧) * tau (j-1) = tau j := by rw [← tau_succ,sub_add_cancel]
  rw [tau_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hd,Int.cast_add,Int.cast_one,
    add_sub_cancel_right,mul_add (tau 1),mul_left_comm (tau 1) (j : K⟦X⟧),ht]
  ring

private lemma tau_derivative (j : ℤ) :
    PowerSeries.derivative (tau j) = -(j : K⟦X⟧) * tau (j-1) := by
  rw [neg_mul,← add_eq_zero_iff_eq_neg]
  induction j using Int.induction_on with
  | zero =>
    have h0 : (tau 0 : K⟦X⟧) = 1 := by rw [tau,LaurentPolynomial.T_zero,map_one]
    rw [h0,PowerSeries.derivative_one,Int.cast_zero,zero_mul,add_zero]
  | succ n ih => rw [tau_step,ih,mul_zero]
  | pred n ih =>
    have hu : IsUnit (tau 1 : K⟦X⟧) := (LaurentPolynomial.isUnit_T (R:=K) 1).map (Decay.expand (R:=K))
    apply hu.mul_left_cancel
    rw [← tau_step,sub_add_cancel,ih,mul_zero]

private lemma tau_monomial (j : ℤ) (a : K) :
    PowerSeries.X * PowerSeries.derivative (Decay.expand (C a * LaurentPolynomial.T j)) =
      Decay.expand (C ((j : K)*a) * LaurentPolynomial.T j - C ((j : K)*a) * LaurentPolynomial.T (j-1)) := by
  have hc (b : K) : Decay.expand (C b) = PowerSeries.C b := by
    rw [Decay.expand,LaurentPolynomial.eval₂_C]
  rw [map_mul Decay.expand,hc,map_sub Decay.expand,map_mul Decay.expand,map_mul Decay.expand,
    hc,Derivation.leibniz,PowerSeries.derivative_C,
    smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  change PowerSeries.X * (PowerSeries.C a * PowerSeries.derivative (tau j)) =
    PowerSeries.C ((j:K)*a) * tau j - PowerSeries.C ((j:K)*a) * tau (j-1)
  have ht : (tau j : K⟦X⟧) = (1-PowerSeries.X) * tau (j-1) := by
    rw [← tau_one,← tau_succ,sub_add_cancel]
  rw [tau_derivative,ht,map_mul PowerSeries.C,map_intCast]
  ring

private lemma euler_image (f : K[T;T⁻¹]) (n : ℕ) :
    ∃ g : K[T;T⁻¹], PowerSeries.X * PowerSeries.derivative (Decay.expand f) = Decay.expand g ∧
      g.coeff (n:ℤ) = (n:K)*f.coeff (n:ℤ) - (n+1:K)*f.coeff ((n:ℤ)+1) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g,hg,eg⟩ := hp
    obtain ⟨h,hh,eh⟩ := hq
    refine ⟨g+h, ?_, ?_⟩
    · rw [map_add,map_add,mul_add,hg,hh,map_add]
    · simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,eg,eh]
      ring
  | C_mul_T j a =>
    refine ⟨_,tau_monomial j a,?_⟩
    simp only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,sub_eq_iff_eq_add]
    split_ifs with h₁ h₂ h₂
    · omega
    · simp [h₁]
    · simp [h₂]
    · simp

theorem expand_euler_coeff {f g : K[T;T⁻¹]}
    (h : PowerSeries.X * PowerSeries.derivative (Decay.expand f) = Decay.expand g) (n : ℕ) :
    g.coeff (n:ℤ) = (n:K)*f.coeff (n:ℤ) - (n+1:K)*f.coeff ((n:ℤ)+1) := by
  obtain ⟨p,hp,he⟩ := euler_image f n
  rw [Decay.expand_injective (h.symm.trans hp),he]

end Turns.Reversal.Straight.Infinity
