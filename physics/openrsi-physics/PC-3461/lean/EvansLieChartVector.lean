import EvansChartJets

/-! Separated, torus-invariant displacement fields. The slots in their
radial coefficient vector are the log-radial direction, time, Hopf fibre
and two base harmonics. The last coordinate component thus includes y. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Finset Matrix
noncomputable section
namespace PC3461.Evans.Symbol

open Function2 in
def xiBasis (i k : Idx) : Function2 :=
  let Y := rat 1 2 * (3*m^2-1)
  let G := 3*m
  match i.val,k.val with
  | 0,1 => Y
  | 1,2 => Y
  | 1,4 => -(rat 1 2 * m * G)
  | 2,3 => (1-m^2)*G
  | 3,4 => G
  | 4,0 => r*Y
  | _,_ => 0

def xi (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (i : Idx) :=
  Real.exp (p.w*τ) * ∑ k, (xiBasis i k).v.val p * V p.r k

def xiLine (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (k i : Idx) (z : ℝ) :=
  xi V (advance τ k z) (slide p k z) i

/-- Coordinate Lie derivative of the background along xi. -/
def lie (V : ℝ → Amplitude) (τ : ℝ) (p : Domain) (i j : Idx) :=
  ∑ k, (xi V τ p k * deriv (fun z => (met i j).v.val (slide p k z)) 0 +
    (met k j).v.val p * deriv (xiLine V τ p i k) 0 +
    (met i k).v.val p * deriv (xiLine V τ p j k) 0)

variable (V : ℝ → Amplitude) (τ : ℝ) (p : Domain)

theorem xi_components :
    let Y := (3*p.m^2-1)/2
    let G := 3*p.m
    let A := V p.r
    xi V τ p = Real.exp (p.w*τ) •
      ![A 1*Y,A 2*Y-p.m*A 4*G/2,A 3*(1-p.m^2)*G,A 4*G,p.r*A 0*Y] := by
  have h3 : (Function2.v 3).val p = 3 := by
    rw [Function2.v_nat 3, Scalar.val_nat 3]; norm_num
  funext i
  fin_cases i <;> norm_num [xi,xiBasis,Fin.sum_univ_succ,h3,Idx] <;> ring

theorem xi_jet {v : Amplitude} (hv : ∀ i, HasDerivAt (fun y => V y i) (v i) p.r)
    (k i : Idx) :
    HasDerivAt (xiLine V τ p k i)
      (Real.exp (p.w*τ) * ∑ l, (slope p k (xiBasis i l)*V p.r l +
        (xiBasis i l).v.val p * (axis 4 k*v l))) 0 := by
  unfold xiLine xi
  simp only [slide_w,mul_sum]
  apply HasDerivAt.fun_sum
  intro l _
  have hd : HasDerivAt (fun y => V y l) (v l) (slide p k 0).r := by
    rw [slide_zero]; exact hv l
  have ht := ((advance_deriv τ k).const_mul p.w).exp
  apply (ht.mul ((chart_deriv (xiBasis i l) p k).mul
    (hd.scomp 0 (slide_r p k)))).congr_deriv
  simp only [Pi.mul_apply,Function.comp_apply,slide_zero,advance_zero,slope,smul_eq_mul]
  ring

#print axioms xi_components
#print axioms xi_jet
end PC3461.Evans.Symbol
