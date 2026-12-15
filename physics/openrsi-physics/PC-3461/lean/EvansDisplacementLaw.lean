import EvansDisplacementTest
import EvansDisplacementJunction

/-! The gauge jet matrix transports radial gauge displacements into
solutions of the same twenty-component physical ODE as both end families. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Matrix Finset
noncomputable section
namespace PC3461.Evans.Symbol

theorem G_deriv {y u : ℝ} (hy : 0 < y) (hu : 0 < u) (i : Fin 20) (j : Fin 5) :
    HasDerivAt (fun r => G r u i j)
      (((∑ k, coeff y u i k * G y u k j) - (∑ k, G y u i k * L y u k j)) / y) y := by
  let p : Domain := ⟨⟨y,u,0⟩,hy,hu,by norm_num⟩
  have h := Scalar.sound (displacement_test i j) p
  simp only [displacementDefect,Scalar.val_sub,Scalar.val_sum,Scalar.val_mul,
    Fraction.expr_eq _ (disp_radial _ _),Fraction.expr_eq _ (shiftLaw_radial _ _),
    Fraction.expr_eq _ (evolution_radial _ _)] at h
  have hd := fraction_derivative p _ (disp_radial i j)
  rw [sub_eq_zero.mp h] at hd
  exact hd

theorem G_moving {u : ℝ} (hu : 0 < u) {g : ℝ → Amplitude} {y : ℝ} (hy : 0 < y)
    (hg : ∀ i, HasDerivAt (fun t => g t i) (((L y u).mulVec (g y)) i / y) y) (i : Fin 20) :
    HasDerivAt (fun t => ((G t u).mulVec (g t)) i)
      ((∑ j, coeff y u i j * (G y u).mulVec (g y) j) / y) y := by
  have h (j : Fin 5) (_ : j ∈ univ) := (G_deriv hy hu i j).mul (hg j)
  refine (HasDerivAt.fun_sum h).congr_deriv ?_
  simp only [sum_add_distrib,div_mul_eq_mul_div,← mul_div_assoc,← sum_div,← add_div,
    sub_mul,sum_sub_distrib,sum_mul,mulVec,dotProduct,mul_sum,mul_assoc]
  rw [sum_comm (f := fun j k => coeff y u i k * (G y u k j * g y j)),
    sum_comm (f := fun j k => G y u i k * (L y u k j * g y j)),sub_add_cancel]

#print axioms G_deriv
#print axioms G_moving
end PC3461.Evans.Symbol
