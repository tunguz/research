import EvansDefect

/-! The kinematic equations identify the first derivatives of the
perturbation for an arbitrary radial profile. A discrepancy E in the
second radial derivatives contributes only to the yy part of its Hessian. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Finset
noncomputable section
namespace PC3461.Evans.Symbol

private def extra (y : ℝ) (E : ℝ → Fin 10 → ℝ) : Jet :=
  Fin.append (fun _ : Fin 10 => (0:ℝ)) (fun l => y * E y l)

private theorem transpose_step (p : Domain) (k : Idx) (V : Jet) (f : Dir → ℝ) :
    ∑ t, f t * (axis 4 k * ((∑ l, coeff p.r p.w t l * V l) / p.r)) =
    ∑ t, (axis 4 k * dual p f t / p.r) * V t := by
  simp only [dual,div_mul_eq_mul_div,mul_sum,sum_mul,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem offShell_slide (u : ℝ) (J : ℝ → Jet) (E : ℝ → Fin 10 → ℝ)
    (τ : ℝ) (p : Domain) (k : Idx) (hJ : offShell u J E) (hw : p.w = u)
    (f g : Dir → Scalar) (D : Dir → ℝ) (B : ℝ)
    (hD : ∀ t, HasDerivAt (fun z => (f t).val (slide p k z)) (D t) 0)
    (hB : ∑ t, (f t).val p * (axis 4 k * extra p.r E t) = B)
    (hg : ∀ t, (g t).val p = axis 0 k * p.w * (f t).val p + D t +
      axis 4 k * dual p (fun d => (f d).val p) t / p.r) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh f)
      ((solution u J τ p).weigh g + Real.exp (u*τ)*B) 0 := by
  subst u
  have hj (t : Dir) : HasDerivAt (fun z => J (slide p k z).r t)
      (axis 4 k * ((∑ l, coeff p.r p.w t l * J p.r l) / p.r + extra p.r E t)) 0 := by
    have H : HasDerivAt (fun z => J z t)
        ((∑ l, coeff p.r p.w t l * J p.r l) / p.r + extra p.r E t) (slide p k 0).r := by
      rw [slide_zero]; exact hJ p.r p.hr t
    exact H.scomp 0 (slide_r p k)
  have ht := ((advance_deriv τ k).const_mul p.w).exp
  apply (ht.mul (HasDerivAt.fun_sum (u := univ)
    (fun t _ => (hD t).mul (hj t)))).congr_deriv
  have he : (∑ t, axis 0 k * p.w * (f t).val p * J p.r t) =
      axis 0 k * p.w * ∑ t, (f t).val p * J p.r t := by
    simp only [mul_sum,mul_assoc]
  simp only [solution,Response.weigh,Pi.mul_apply,advance_zero,slide_zero,hg,mul_add,
    add_mul,sum_add_distrib,he,hB,transpose_step]
  ring

variable (u : ℝ) (J : ℝ → Jet) (E : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain)

private theorem offShell_first (k : Idx) (hJ : offShell u J E) (hw : p.w = u) (i j : Idx) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh
      (fun t => (top i j t).v)) ((solution u J τ p).weigh (fun t => velocity i j t k)) 0 := by
  refine (offShell_slide u J E τ p k hJ hw _ (fun t => velocity i j t k) _ 0
    (fun t => chart_deriv (top i j t) p k) ?_ ?_).congr_deriv (by simp)
  · rw [Fin.sum_univ_add (a := 10) (b := 10)]
    simp only [extra,top,Fin.append_left,Fin.append_right,Function2.v_zero,Scalar.val_zero,
      zero_mul,mul_zero,sum_const_zero,zero_add]
  · intro t
    rw [velocity_val,dual_top p i j t (fun x => x.v.val p) (Scalar.val_zero p)]
    rfl

private theorem offShell_second (k : Idx) (hJ : offShell u J E) (hw : p.w = u) (l i j : Idx) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh
      (fun t => velocity i j t l)) ((solution u J τ p).weigh (fun t => hessian i j t k l) +
      Real.exp (u*τ) * (axis 4 k * axis 4 l * driver p (E p.r) i j)) 0 := by
  apply offShell_slide u J E τ p k hJ hw _ _ _ _ (velocity_deriv p k l i j)
  · rw [Fin.sum_univ_add (a := 10) (b := 10)]
    simp only [extra,velocity_val,top,bottom,Fin.append_left,Fin.append_right,slope_zero,
      zero_add,mul_zero,sum_const_zero,driver,mul_sum]
    have hr := p.hr
    exact sum_congr rfl fun _ _ => by field_simp
  · intro t
    rw [hessian_val,dual_velocity,velocity_val]
    unfold curve slope
    have hr := p.hr
    field_simp
    ring

variable (ε : ℝ) (k : Idx) (hJ : offShell u J E) (hw : p.w = u)
include hJ hw

theorem offShell_g (i j : Idx) :
    HasDerivAt (fun z => (generic u J τ p ε k z).g i j)
      (((solution u J τ p).path ε).d k i j) 0 :=
  (chart_deriv (met i j) p k).add ((offShell_first u J E τ p k hJ hw i j).const_mul ε)

theorem offShell_d (l i j : Idx) :
    HasDerivAt (fun z => (generic u J τ p ε k z).d l i j)
      (((solution u J τ p).path ε).dd k l i j +
        ε * (Real.exp (u*τ) * (axis 4 k * axis 4 l * driver p (E p.r) i j))) 0 := by
  apply ((chart_second (met i j) p k l).add
    ((offShell_second u J E τ p k hJ hw l i j).const_mul ε)).congr_deriv
  rw [mul_add,← add_assoc]
  rfl

#print axioms offShell_g
#print axioms offShell_d
end PC3461.Evans.Symbol
