import EvansCutoffLogChart

/-! A generator on an open collar with ordinary first derivatives.
There are no assumptions on its radial gauge, time dependence or Fourier
content. The two angle variables are periodic. No bounds or extension
at the horizon are assumed. -/
open Set Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Geometry
open Symbol

structure Generator (d : ℝ) where
  X : Idx → Components
  dX : Idx → ℝ → ℝ → ℝ → Profile
  radial : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ k,
    Partial (fun z => (X k).val z τ μ) (dX k t τ μ) t

namespace Generator
variable {d : ℝ} (F : Generator d)

def grad (t τ μ : ℝ) (a : Angles) (k : Idx) : Idx → ℝ :=
  Fin.snoc (fun i : Tangent => (F.X k).D i t τ μ a) (t*(1-t)*F.dX k t τ μ a)

theorem grad_r (t τ μ : ℝ) (a : Angles) (k : Idx) :
    F.grad t τ μ a k 4 = t*(1-t)*F.dX k t τ μ a := rfl

theorem grad_tangent (t τ μ : ℝ) (a : Angles) (k : Idx) (i : Tangent) :
    F.grad t τ μ a k i.castSucc = (F.X k).D i t τ μ a := by
  rw [grad,Fin.snoc_castSucc]

/-- Ordinary coordinate Lie formula in the log-radial chart, using
time and torus invariance of the Kerr background only. -/
def coordinateLie (t τ μ : ℝ) (a : Angles) (i j : Idx) :=
  t*(1-t)*deriv (fun z => logMetric z μ i j) t * (F.X 4).val t τ μ a +
    deriv (fun z => logMetric t z i j) μ * (F.X 2).val t τ μ a +
    ∑ k, (logMetric t μ k j * F.grad t τ μ a k i +
      logMetric t μ i k * F.grad t τ μ a k j)

def generates (s : Rate) (H : MetricField) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) d, ∀ ht : t ∈ Ioo (0:ℝ) 1, ∀ τ, ∀ μ (hm : μ ∈ Ioo (-1:ℝ) 1),
    ∀ a i j, let p := compactPoint s ht hm
      F.coordinateLie t τ μ a i j = toLog p.r (H τ p) i j

theorem coord_uu (t τ μ : ℝ) (a : Angles) :
    F.coordinateLie t τ μ a 4 4 =
      t*(1-t)*(deriv (fun z => lapse z ^ 2) t * (F.X 4).val t τ μ a +
        (2*lapse t^2)*F.dX 4 t τ μ a) := by
  rw [coordinateLie,Fin.sum_univ_castSucc]
  simp only [show Fin.last 4 = 4 from rfl,log_uu,log_iu,log_ui,grad_r,deriv_const,
    zero_mul,add_zero,sum_const_zero,zero_add]
  ring

theorem coord_ui {t : ℝ} (ht : t < 1) (τ μ : ℝ) (a : Angles) (i : Tangent) :
    F.coordinateLie t τ μ a 4 i.castSucc =
      lapse t^2 * (F.X 4).D i t τ μ a + (7/5*t) *
        ∑ j : Tangent, metric t μ i j * F.dX j.castSucc t τ μ a := by
  rw [coordinateLie,Fin.sum_univ_castSucc]
  simp only [show Fin.last 4 = 4 from rfl,log_uu,log_ij,log_ui,grad_r,grad_tangent,
    deriv_const,zero_mul,mul_zero,add_zero,zero_add]
  rw [add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  have hs : metric t μ j i = metric t μ i j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [hs,← scale_tangent t ht]
  ring

theorem coord_ij {t : ℝ} (ht : t < 1) (τ μ : ℝ) (a : Angles)
    {i j : Tangent} (hi : i ≠ 0) :
    F.coordinateLie t τ μ a i.castSucc j.castSucc =
      scaleX t * (metricDot t μ i j * (F.X 4).val t τ μ a +
        deriv (fun z => metric t z i j) μ * (F.X 2).val t τ μ a +
        ∑ k : Tangent, (metric t μ k j * (F.X k.castSucc).D i t τ μ a +
          metric t μ i k * (F.X k.castSucc).D j t τ μ a)) := by
  rw [coordinateLie,Fin.sum_univ_castSucc,log_tangent_dot ht μ hi]
  simp only [show Fin.last 4 = 4 from rfl,log_ij,log_iu,log_ui,grad_tangent,
    zero_mul,add_zero,deriv_const_mul_field,mul_add,mul_sum,mul_assoc]

end Generator
#print axioms Generator.coord_uu
#print axioms Generator.coord_ui
#print axioms Generator.coord_ij
end PC3461.Evans.Geometry
