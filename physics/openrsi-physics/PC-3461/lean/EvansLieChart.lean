import EvansLieChartTest

/-! For a solution of the residual displacement equation, the complete
five-dimensional Lie derivative is the field obtained from G V.
This includes the vanishing of the mixed and radial entries. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Finset Matrix
noncomputable section
namespace PC3461.Evans.Symbol

theorem xiPrime_val (p : Domain) (i k l : Idx) :
    (xiPrime i k l).val p =
      slope p k (xiBasis i l) + axis 4 k * p.r⁻¹ *
        ∑ u, (xiBasis i u).v.val p * L p.r p.w u l := by
  fin_cases k <;> norm_num [xiPrime,axis,slope,diff,Den.val,
    Fraction.expr_eq _ (shiftLaw_radial _ _),L]

theorem xi_prime_sum (p : Domain) (i k : Idx) (v : Amplitude) :
    ∑ l, (xiPrime i k l).val p * v l =
      ∑ l, (slope p k (xiBasis i l)*v l +
        (xiBasis i l).v.val p * (axis 4 k*((L p.r p.w *ᵥ v) l / p.r))) := by
  simp only [xiPrime_val,add_mul,sum_add_distrib,mulVec,dotProduct,div_eq_mul_inv,
    mul_sum,sum_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem plane_sum (p : Domain) (i j : Idx) (v : Amplitude) :
    ∑ l, (planeCoef i j l).val p * v l =
      ∑ t, (top i j t).v.val p * (G p.r p.w *ᵥ v) t := by
  simp only [planeCoef,Scalar.val_sum,Scalar.val_mul,Fraction.expr_eq _ (disp_radial _ _),
    G,mulVec,dotProduct,of_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable (V : ℝ → Amplitude) (τ : ℝ) (p : Domain)
  (hv : ∀ i, HasDerivAt (fun y => V y i) ((L p.r p.w *ᵥ V p.r) i / p.r) p.r)
include hv

theorem xi_residual (k i : Idx) :
    HasDerivAt (xiLine V τ p k i)
      (Real.exp (p.w*τ) * ∑ l, (xiPrime i k l).val p * V p.r l) 0 := by
  rw [xi_prime_sum]
  exact xi_jet V τ p hv k i

theorem lie_eq (i j : Idx) :
    lie V τ p i j = Real.exp (p.w*τ) * ∑ t, (top i j t).v.val p * (G p.r p.w *ᵥ V p.r) t := by
  have he (l : Idx) : (planeCoef i j l).val p = (lieCoef i j l).val p :=
    (Scalar.sound_eq (lie_test i j l) p).symm
  rw [← plane_sum]
  simp only [he,lieCoef,Scalar.val_sum,Scalar.val_add,Scalar.val_mul,sum_mul]
  rw [sum_comm,mul_sum]
  unfold lie
  apply sum_congr rfl
  intro k _
  rw [(chart_deriv (met i j) p k).deriv,(xi_residual V τ p hv i k).deriv,
    (xi_residual V τ p hv j k).deriv,xi]
  simp only [mul_sum,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem lie_radial (i : Idx) : lie V τ p i 4 = 0 := by
  rw [lie_eq V τ p hv]
  have hz (t) : (top i 4 t).v = 0 := by
    induction t using Fin.addCases (m := 10) (n := 10) with
    | left l => rw [top,Fin.append_left,orient_radial]; rfl
    | right l => rw [top,Fin.append_right]; rfl
  simp [hz]

#print axioms xi_residual
#print axioms lie_eq
#print axioms lie_radial
end PC3461.Evans.Symbol
