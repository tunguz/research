import EvansChartPath

/-! Coordinate derivatives on the entire open exterior. A linear form
on radial states differentiates by the transpose evolution equation,
so the same differential tables work after the two sides are joined. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Finset
noncomputable section
namespace PC3461.Evans.Symbol

def isRadial (u : ℝ) (J : ℝ → Jet) :=
  ∀ y : ℝ, 0 < y → ∀ i, HasDerivAt (fun z => J z i)
    ((∑ t, coeff y u i t * J y t)/y) y

def solution (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) : Response :=
  ⟨p,Real.exp (u*τ),J p.r⟩

def dual (p : Domain) (f : Dir → ℝ) (t : Dir) :=
  ∑ j, f j * coeff p.r p.w j t

theorem dual_top (p : Domain) (i j : Idx) (t : Dir)
    (F : Function2 → ℝ) (hF : F 0 = 0) :
    dual p (fun d => F (top i j d)) t = F (bottom i j t) := by
  unfold dual
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [top, Fin.append_left, Fin.append_right, hF, zero_mul, sum_const_zero,add_zero]
  have ht (h : Fin 10) :
      coeff p.r p.w (Fin.castAdd 10 h) t = if Fin.natAdd 10 h = t then 1 else 0 := by
    rw [coeff,radial_upper_row]
    split <;> simp [Fraction.one,Fraction.zero,Fraction.val,Fraction.param]
  induction t using Fin.addCases (m := 10) (n := 10) with
  | left l =>
    have hne (h : Fin 10) : Fin.natAdd 10 h ≠ Fin.castAdd 10 l := by
      intro H
      have e := congrArg Fin.val H
      change 10 + h.val = l.val at e
      omega
    simp only [ht,hne,ite_false,mul_zero,sum_const_zero,bottom,Fin.append_left,hF]
  | right l =>
    have he (h : Fin 10) : Fin.natAdd 10 h = Fin.natAdd 10 l ↔ h = l := by
      exact (Fin.natAdd_injective 10 10).eq_iff
    simp only [ht,he,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,bottom,
      Fin.append_right]

theorem dual_bottom (p : Domain) (i j : Idx) (t : Dir) :
    dual p (fun d => (bottom i j d).v.val p) t = accelPart p i j t := by
  unfold dual
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [bottom,Fin.append_left,Fin.append_right,Function2.v_zero,Scalar.val_zero,
    zero_mul,sum_const_zero,zero_add,accelPart]

theorem dual_velocity (p : Domain) (i j l : Idx) (t : Dir) :
    dual p (fun d => (velocity i j d l).val p) t =
    slope p l (bottom i j t) + axis 4 l * accelPart p i j t / p.r := by
  rw [← dual_top p i j t (slope p l) (slope_zero p l),← dual_bottom p i j t]
  simp only [dual,velocity_val,add_mul,sum_add_distrib,mul_sum,sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem slide_dual (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) (k : Idx)
    (hJ : isRadial u J) (hw : p.w = u) (f g : Dir → Scalar) (D : Dir → ℝ)
    (hD : ∀ t, HasDerivAt (fun z => (f t).val (slide p k z)) (D t) 0)
    (hg : ∀ t, (g t).val p = axis 0 k * p.w * (f t).val p + D t +
      axis 4 k * dual p (fun d => (f d).val p) t / p.r) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh f)
      ((solution u J τ p).weigh g) 0 := by
  subst u
  have hj (t : Dir) : HasDerivAt (fun z => J (slide p k z).r t)
      (axis 4 k * ((∑ l, coeff p.r p.w t l * J p.r l) / p.r)) 0 := by
    have H : HasDerivAt (fun z => J z t)
        ((∑ l, coeff p.r p.w t l * J p.r l) / p.r) (slide p k 0).r := by
      rw [slide_zero]; exact hJ p.r p.hr t
    exact H.scomp 0 (slide_r p k)
  have ht := ((advance_deriv τ k).const_mul p.w).exp
  apply (ht.mul (HasDerivAt.fun_sum (u := univ)
    (fun t _ => (hD t).mul (hj t)))).congr_deriv
  simp only [solution,Response.weigh,Pi.mul_apply,advance_zero,slide_zero,hg,dual,
    add_mul,sum_add_distrib,div_mul_eq_mul_div,mul_sum,sum_mul,sum_div]
  rw [sum_comm]
  simp only [mul_add,mul_sum]
  ring_nf

  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem velocity_deriv (p : Domain) (k l i j : Idx) (t : Dir) :
    HasDerivAt (fun z => (velocity i j t l).val (slide p k z))
      (axis 0 l * p.w * (diff (top i j t) k).val p + (second (top i j t) k l).val p +
        ((axis 4 l * (diff (bottom i j t) k).val p) * p.r -
          axis 4 l * (bottom i j t).v.val p * axis 4 k) / p.r^2) 0 := by
  simp only [velocity_val]
  have h : (slide p k 0).r ≠ 0 := (slide p k 0).hr.ne'
  apply ((slope_deriv p (top i j t) k l).add
    (((chart_deriv (bottom i j t) p k).const_mul (axis 4 l)).div (slide_r p k) h)).congr_deriv
  simp only [slide_zero]

variable (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) (k : Idx)
  (hJ : isRadial u J) (hw : p.w = u)
include hJ hw

theorem solution_first (i j : Idx) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh
      (fun t => (top i j t).v)) ((solution u J τ p).weigh (fun t => velocity i j t k)) 0 := by
  apply slide_dual u J τ p k hJ hw _ _ _ (fun t => chart_deriv (top i j t) p k)
  intro t
  rw [velocity_val,dual_top p i j t (fun x => x.v.val p) (Scalar.val_zero p)]
  rfl

theorem solution_second (l i j : Idx) :
    HasDerivAt (fun z => (solution u J (advance τ k z) (slide p k z)).weigh
      (fun t => velocity i j t l)) ((solution u J τ p).weigh (fun t => hessian i j t k l)) 0 := by
  apply slide_dual u J τ p k hJ hw _ _ _ (velocity_deriv p k l i j)
  intro t
  rw [hessian_val,dual_velocity,velocity_val]
  unfold curve slope
  have hr := p.hr
  field_simp
  ring

#print axioms solution_first
#print axioms solution_second
end PC3461.Evans.Symbol
