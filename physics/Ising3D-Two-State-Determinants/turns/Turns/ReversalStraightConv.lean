import Turns.ReversalStraightConvHigh
import Turns.ReversalStraightConvPairs
import Turns.ReversalStraightConvEuler

/-!
# Euler recursion at infinity

The convolution has finitely many terms for each fixed parameter exponent.
When the second factor has zero constant row, induction on total parameter
degree bounds the polynomial part of the first factor as well. Taking the
highest allowed coefficient then commutes with the finite convolution and
the grouping by the two exposed degrees.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Finset PowerSeries
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] {u : K} {Z F : Exp → K[T;T⁻¹]}

theorem Conv.laurent (h : Conv u Z F) (d : Exp) (n : ℕ) :
    u * ((n:K)*(Z d).coeff (n:ℤ) - (n+1:K)*(Z d).coeff ((n:ℤ)+1)) =
      6 * ∑ ab ∈ expPairs d, (Z ab.1 * F ab.2).coeff (n:ℤ) := by
  let A := ∑ ab ∈ expPairs d, Z ab.1 * F ab.2
  have e : X * derivative (Decay.expand (Z d)) =
      Decay.expand (LaurentPolynomial.C (6/u) * A) := by
    have e₁ : Decay.expand (LaurentPolynomial.C (6/u)) = C (6/u) := by
      rw [Decay.expand,LaurentPolynomial.eval₂_C]
    have e₂ : C (6/u) = C u⁻¹ * (6 : K⟦X⟧) := by
      rw [div_eq_inv_mul,map_mul,map_ofNat]
    unfold A
    rw [map_mul, e₁, e₂, map_sum, mul_assoc]
    simp_rw [map_mul]
    rw [← h.relation d, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h.nz, map_one, one_mul]
  have ev := expand_euler_coeff e n
  rw [← ev, show (LaurentPolynomial.C (6/u) * A).coeff (n:ℤ) = (6/u) * A.coeff (n:ℤ) from
    AddMonoidAlgebra.coeff_single_zero_mul _ _ _]
  unfold A
  rw [AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', ← mul_assoc, div_eq_inv_mul, ← mul_assoc, mul_inv_cancel₀ h.nz, one_mul]

private lemma earlier {d : Exp} {ab : Exp × Exp} (h : ab ∈ expPairs d) (hn : ab.2 ≠ 0) :
    main ab.1 + aux ab.1 < main d + aux d := by
  have hpos : 0 < main ab.2 + aux ab.2 := by
    by_contra! h
    apply hn
    unfold main aux at h
    funext i
    fin_cases i <;> simp <;> omega
  rw [mem_expPairs.mp h, main_add]
  simp only [aux,Pi.add_apply] at hpos ⊢
  omega

variable [CharZero K]

theorem Conv.growth (h : Conv u Z F) (hf : Growth F) : Growth Z := by
  intro d
  induction he : main d + aux d using Nat.strong_induction_on generalizing d with
  | ind r ih =>
    let n := (LaurentPolynomial.trunc (Z d)).natDegree
    by_contra! hn
    have hc : main d < n := hn
    have zero : ∀ ab ∈ expPairs d, (Z ab.1 * F ab.2).coeff (n:ℤ) = 0 := by
      intro ab hab
      by_cases h0 : ab.2 = 0
      · simp [h0,h.origin]
      have hl := earlier hab h0
      rw [he] at hl
      apply coeff_above (degree_mul (ih _ hl ab.1 rfl) (hf ab.2))
      rw [mem_expPairs.mp hab,main_add] at hc
      exact_mod_cast hc
    have upper : (Z d).coeff ((n:ℤ)+1) = 0 :=
      coeff_above (f:=Z d) (n:=n) le_rfl (by omega)
    have e := h.laurent d n
    rw [sum_eq_zero zero, mul_zero, upper, mul_zero, sub_zero] at e
    have hp : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have zz : (LaurentPolynomial.trunc (Z d)).coeff n = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h.nz)).resolve_left hp
    unfold n at zz
    rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at zz
    rw [zz] at hn
    simp at hn

theorem Conv.high (h : Conv u Z F) (hf : Growth F) (n : ℕ) (d : Exp) (hd : d ∈ top n) :
    u * n * high Z n d = 6 * ∑ ij ∈ antidiagonal n, conv (high Z) (high F) ij.1 ij.2 d := by
  have hz := h.growth hf
  rw [← pair_conv _ _ hd, ← (mem_top.mp hd).1, high_eq_signed hz]
  have e := h.laurent d (main d)
  rw [coeff_above (hz d) (k:=(main d:ℤ)+1) (by omega),mul_zero,sub_zero,← mul_assoc] at e
  rw [← mul_assoc, e, mul_assoc, sum_mul]
  exact congrArg (fun c : K => 6*c) (sum_congr rfl fun _ hab => signed_pair hz hf hab)

end Turns.Reversal.Straight.Infinity
