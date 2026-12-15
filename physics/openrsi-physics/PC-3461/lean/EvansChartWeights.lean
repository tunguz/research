import EvansChartDeriv
import EvansUnscaleRegular

/-! Interpret the differential tables as products of an angular coefficient,
a radial amplitude and a time exponential. Here Q' and Q'' use y as
their variable. The lower half of the physical state is y Q'. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
open Finset
noncomputable section
namespace PC3461.Evans.Symbol

def W (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) (f : Dir → Scalar) :=
  Real.exp (w s * τ) * ∑ t, (f t).val p * physicalSum b s a p.r t

def slope (p : Domain) (k : Idx) (f : Function2) :=
  axis 0 k * p.w * f.v.val p + (diff f k).val p

def curve (p : Domain) (k l : Idx) (f : Function2) :=
  axis 0 k * p.w * slope p l f +
    (axis 0 l * p.w * (diff f k).val p + (second f k l).val p)

def accelPart (p : Domain) (i j : Idx) (t : Dir) :=
  ∑ h : Fin 10, (orient i j h).v.val p * coeff p.r p.w (Fin.natAdd 10 h) t

theorem slope_zero (p : Domain) (k : Idx) : slope p k 0 = 0 := by
  fin_cases k <;> norm_num [slope,diff] <;> exact Scalar.val_zero p

theorem curve_zero (p : Domain) (k l : Idx) : curve p k l 0 = 0 := by
  have h1 : (diff 0 k).val p = 0 := by fin_cases k <;> exact Scalar.val_zero p
  have h2 : (second 0 k l).val p = 0 := by
    fin_cases k <;> fin_cases l <;> exact Scalar.val_zero p
  simp [curve,slope_zero,h1,h2]

theorem velocity_val (p : Domain) (i j : Idx) (t : Dir) (k : Idx) :
    (velocity i j t k).val p =
      slope p k (top i j t) + axis 4 k * (bottom i j t).v.val p / p.r := by
  fin_cases k <;> norm_num [velocity,slope,axis,diff,Den.val,div_eq_mul_inv]

theorem acceleration_val (p : Domain) (i j : Idx) (t : Dir) :
    (acceleration i j t).val p =
      (top i j t).drr.val p + 2*(bottom i j t).dr.val p/p.r +
        (accelPart p i j t - (bottom i j t).v.val p)/p.r^2 := by
  norm_num [acceleration,Scalar.val_nat 2,Den.val,div_eq_mul_inv,accelPart,
    Fraction.expr_eq _ (evolution_radial _ _),coeff]

theorem hessian_val (p : Domain) (i j : Idx) (t : Dir) (k l : Idx) :
    (hessian i j t k l).val p = curve p k l (top i j t) +
      (axis 4 k * slope p l (bottom i j t) + axis 4 l * slope p k (bottom i j t))/p.r +
      axis 4 k * axis 4 l * ((accelPart p i j t - (bottom i j t).v.val p)/p.r^2) := by
  fin_cases k <;> fin_cases l <;>
    norm_num [hessian,velocity_val,acceleration_val,curve,slope,axis,diff,second,
      Den.val,div_eq_mul_inv] <;> ring_nf
  simp

def Q (b : Side) (s : Rate) (a : Amplitude) (p : Domain) (h : Fin 10) :=
  physicalSum b s a p.r (Fin.castAdd 10 h)
def dQ (b : Side) (s : Rate) (a : Amplitude) (p : Domain) (h : Fin 10) :=
  physicalSum b s a p.r (Fin.natAdd 10 h) / p.r
def ddQ (b : Side) (s : Rate) (a : Amplitude) (p : Domain) (h : Fin 10) :=
  ((∑ t, coeff p.r p.w (Fin.natAdd 10 h) t * physicalSum b s a p.r t) -
    physicalSum b s a p.r (Fin.natAdd 10 h)) / p.r^2

variable (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) (i j : Idx)

theorem top_sum (K : Function2 → ℝ) (hK : K 0 = 0) :
    ∑ t, K (top i j t) * physicalSum b s a p.r t =
      ∑ h, K (orient i j h) * Q b s a p h := by
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [top, Fin.append_left, Fin.append_right, hK,zero_mul,sum_const_zero,add_zero,Q]

theorem bottom_sum (K : Function2 → ℝ) (hK : K 0 = 0) :
    ∑ t, K (bottom i j t) / p.r * physicalSum b s a p.r t =
      ∑ h, K (orient i j h) * dQ b s a p h := by
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [bottom, Fin.append_left, Fin.append_right, hK,zero_div,zero_mul,sum_const_zero,
    zero_add,dQ]
  apply sum_congr rfl
  intro h _
  ring

theorem accel_sum :
    ∑ t, ((accelPart p i j t - (bottom i j t).v.val p)/p.r^2) * physicalSum b s a p.r t =
      ∑ h, (orient i j h).v.val p * ddQ b s a p h := by
  have hd : ∑ t, (bottom i j t).v.val p * physicalSum b s a p.r t =
      ∑ h, (orient i j h).v.val p * physicalSum b s a p.r (Fin.natAdd 10 h) := by
    rw [Fin.sum_univ_add (a := 10) (b := 10)]
    simp only [bottom,Fin.append_left,Fin.append_right,Function2.v_zero,Scalar.val_zero,
      zero_mul,sum_const_zero,zero_add]
  simp only [div_mul_eq_mul_div, sub_mul, ← sum_div, sum_sub_distrib,hd,ddQ,mul_div_assoc',
    mul_sub]
  simp only [accelPart,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem W_value :
    W b s a τ p (fun t => (top i j t).v) =
      Real.exp (w s*τ) * ∑ h, (orient i j h).v.val p * Q b s a p h := by
  exact congrArg (Real.exp (w s * τ) * ·) (top_sum b s a p i j (fun x => x.v.val p)
    (Scalar.val_zero p))

theorem W_first (k : Idx) :
    W b s a τ p (fun t => velocity i j t k) =
      Real.exp (w s*τ) * ∑ h, (slope p k (orient i j h) * Q b s a p h +
        axis 4 k * (orient i j h).v.val p * dQ b s a p h) := by
  simp only [W,velocity_val,add_mul,sum_add_distrib]
  rw [top_sum b s a p i j _ (slope_zero p k)]
  rw [bottom_sum b s a p i j (fun x => axis 4 k * x.v.val p) (by simp)]

theorem W_next (k l : Idx) :
    W b s a τ p (fun t => hessian i j t k l) =
      Real.exp (w s*τ) * ∑ h, (curve p k l (orient i j h) * Q b s a p h +
        (axis 4 k * slope p l (orient i j h) + axis 4 l * slope p k (orient i j h)) *
          dQ b s a p h + axis 4 k * axis 4 l * ((orient i j h).v.val p * ddQ b s a p h)) := by
  have he : ∑ t, axis 4 k * axis 4 l *
      ((accelPart p i j t - (bottom i j t).v.val p)/p.r^2) * physicalSum b s a p.r t =
      ∑ h, axis 4 k * axis 4 l * ((orient i j h).v.val p * ddQ b s a p h) := by
    simp only [mul_assoc (axis 4 k * axis 4 l), ← mul_sum, accel_sum]
  simp only [W,hessian_val,add_mul (curve p k l _ + _),add_mul (curve p k l _),
    sum_add_distrib,he]
  rw [top_sum b s a p i j _ (curve_zero p k l)]
  rw [bottom_sum b s a p i j (fun x => axis 4 k * slope p l x + axis 4 l * slope p k x)
    (by simp [slope_zero])]

#print axioms W_value
#print axioms W_first
#print axioms W_next
#print axioms velocity_val
#print axioms hessian_val
#print axioms accel_sum
end PC3461.Evans.Symbol
