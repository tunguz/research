import EvansCodazziTest
import Mathlib.Analysis.Calculus.MeanValue

/-! Transfer the coefficient identities to ordinary derivatives of the
five constraints for any physical radial solution. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Finset Matrix
noncomputable section
namespace PC3461.Evans.Symbol

theorem codazzi_identity (p : Domain) (i : Fin 5) (j : Fin 20) :
    (fracDot (codazzi i j)).val p +
      (∑ k, constraintMatrix p.r p.w i k * coeff p.r p.w k j) +
      (drag i).val p * constraintMatrix p.r p.w i j = (supply i j).val p := by
  have h := Scalar.sound (codazzi_test i j) p
  simp only [codazziResidual,Scalar.val_sub,Scalar.val_add,Scalar.val_mul,Scalar.val_sum,
    Fraction.expr_eq _ (evolution_radial _ _),Fraction.expr_eq _ (codazzi_radial _ _)] at h
  exact sub_eq_zero.mp h

theorem source_zero (p : Domain) (v : Jet) (i : Fin 5)
    (h : i = 4 → ∀ j : Fin 5, j ≠ 4 → (constraintMatrix p.r p.w *ᵥ v) j = 0) :
    ∑ j, (supply i j).val p * v j = 0 := by
  by_cases hi : i = 4
  · have he (k : Fin 5) (hk : k ≠ 4) :
        ∑ j, (codazzi k j).val p.r p.w * v j = 0 := h hi k hk
    simp only [supply,hi,ite_true,Scalar.val_add,Scalar.val_mul,
      Fraction.expr_eq _ (codazzi_radial _ _), add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    rw [he 0 (by decide), he 1 (by decide), he 2 (by decide)]
    simp
  · simp [supply,hi]

theorem row_ode (p : Domain) {S : Set ℝ} {V : ℝ → Jet} (i : Fin 5)
    (hd : ∀ j, HasDerivWithinAt (fun t => V t j)
      ((∑ l, coeff p.r p.w j l * V p.r l) / p.r) S p.r)
    (hz : i = 4 → ∀ j : Fin 5, j ≠ 4 → (constraintMatrix p.r p.w *ᵥ V p.r) j = 0) :
    HasDerivWithinAt (fun y => (constraintMatrix y p.w *ᵥ V y) i)
      (-((drag i).val p * (constraintMatrix p.r p.w *ᵥ V p.r) i) / p.r) S p.r := by
  have hl (j : Fin 20) : HasDerivAt (fun y => constraintMatrix y p.w i j)
      ((fracDot (codazzi i j)).val p / p.r) p.r :=
    fraction_derivative p _ (codazzi_radial i j)
  have hprod (j : Fin 20) (_ : j ∈ univ) :=
    (hl j).hasDerivWithinAt.mul (hd j)
  refine (HasDerivWithinAt.fun_sum hprod).congr_deriv ?_
  let A := constraintMatrix p.r p.w
  let D := (drag i).val p
  let v := V p.r
  let B := coeff p.r p.w
  let C := fun j => (fracDot (codazzi i j)).val p
  have h : (∑ j, C j * v j) + (∑ j, A i j * ∑ l, B j l * v l) +
      D * (A *ᵥ v) i = 0 := by
    rw [← source_zero p _ _ hz]
    simp only [mul_sum]
    rw [sum_comm (f := fun j l => A i j * (B j l * v l))]
    simp only [mulVec,dotProduct,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← codazzi_identity, add_mul,add_mul, sum_mul]
    simp only [A,B,C,D,v,mul_assoc]
  change (∑ j, (C j/p.r * v j + A i j * ((∑ l, B j l * v l)/p.r))) =
    -(D * (A *ᵥ v) i) / p.r
  simp only [sum_add_distrib,div_mul_eq_mul_div,← mul_div_assoc,← sum_div,← add_div]
  exact congrArg (fun a => a/p.r) (eq_neg_of_add_eq_zero_left h)

def attenuation (i : Fin 5) (y : ℝ) : ℝ :=
  1 + 5*y/(5*y+26) + if i = 4 then 5/2*y*((5*y+26)⁻¹ - (5*y+7)⁻¹) else 0

theorem drag_eq (p : Domain) (i : Fin 5) : (drag i).val p = attenuation i p.r := by
  by_cases h : i = 4 <;> norm_num [attenuation,drag,h,Den.val,div_eq_mul_inv]

theorem constraint_law {y u : ℝ} (hy : 0 < y) (hu : 0 < u)
    {S : Set ℝ} {V : ℝ → Jet} (i : Fin 5)
    (hd : ∀ j, HasDerivWithinAt (fun t => V t j)
      ((∑ l, coeff y u j l * V y l) / y) S y)
    (hz : i = 4 → ∀ j : Fin 5, j ≠ 4 → (constraintMatrix y u *ᵥ V y) j = 0) :
    HasDerivWithinAt (fun t => (constraintMatrix t u *ᵥ V t) i)
      (-(attenuation i y * (constraintMatrix y u *ᵥ V y) i)/y) S y := by
  let p : Domain := ⟨⟨y,u,0⟩,hy,hu,by norm_num⟩
  have h := row_ode p (V := V) i hd hz
  rw [drag_eq] at h
  exact h

#print axioms codazzi_identity
#print axioms row_ode
#print axioms constraint_law
end PC3461.Evans.Symbol
