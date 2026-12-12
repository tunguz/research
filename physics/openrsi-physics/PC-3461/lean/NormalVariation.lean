import NormalChristoffel

/- Differentiate the metric in exponential coordinates. The radial
geodesic equation and symmetry of mixed derivatives give a first
variation identity for these coefficients. -/
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Geodesic
open PC3461.Action
attribute [local instance] iD iD' iM iM' iT iT'

def Jac (f : T → T) := fderiv ℝ f
def coef (g : T → MetricForm) (f : T → T) (x u v : T) := g (f x) (Jac f x u) (Jac f x v)
def grad (g : T → MetricForm) (f : T → T) (x w u v : T) :=
  fderiv ℝ g (f x) (Jac f x w) (Jac f x u) (Jac f x v) +
  g (f x) (DD f x w u) (Jac f x v) + g (f x) (Jac f x u) (DD f x w v)

variable {U : Set T} {g : T → MetricForm} {f : T → T} {y : T}

theorem coef_D {x u v : ℝ → T} {w u' v' : T} {t : ℝ}
    (cg : ContDiffAt ℝ ∞ g (f (x t))) (cf : ContDiffAt ℝ ∞ f (x t))
    (dx : HasDerivAt x w t) (du : HasDerivAt u u' t) (dv : HasDerivAt v v' t) :
    HasDerivAt (fun s => coef g f (x s) (u s) (v s))
      (grad g f (x t) w (u t) (v t)+coef g f (x t) u' (v t)+coef g f (x t) (u t) v') t := by
  have k := (cf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dx
  have j := (cg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t k
  have d := ((cf.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt t dx
  apply ((j.clm_apply (d.clm_apply du)).clm_apply (d.clm_apply dv)).congr_deriv
  simp only [grad,coef,DD,Jac,Function.comp_apply,map_add,add_apply]
  ring

theorem grad_scale (g : T → MetricForm) (f : T → T) (x w u v : T) (s : ℝ) :
    grad g f x (s • w) u v=s*grad g f x w u v := by
  simp only [grad,map_smul,smul_apply,smul_eq_mul]
  ring

theorem grad_cube (g : T → MetricForm) (f : T → T) (x u : T) (s : ℝ) :
    grad g f x (s • u) (s • u) (s • u)=s^3*grad g f x u u u := by
  simp only [grad,map_smul,smul_apply,smul_eq_mul]
  ring

theorem coef_scale (g : T → MetricForm) (f : T → T) (x u v : T) (s : ℝ) :
    coef g f x (s • u) v=s*coef g f x u v := by
  simp [coef]

namespace Spray.Family
variable {d : LocalMetric g U} {b : T → Stage} {r : ℝ}
  (h : d.spray.Family b r)
include h

theorem coef_sym (hy : y ∈ ball 0 r) (v w : T) :
    coef g (exp b) y v w=coef g (exp b) y w v := d.sym _ (h.image hy) _ _

theorem variation (hy : y ∈ ball 0 r) (w : T) :
    2*grad g (exp b) y y y w=grad g (exp b) y w y y := by
  have m : DD (exp b) y y w=DD (exp b) y w y :=
    (h.smooth_exp hy).isSymmSndFDerivAt (by simp) y w
  have k := h.acceleration hy
  change DD (exp b) y y y=d.spray.force (exp b y,Jac (exp b) y y) at k
  rw [grad,grad,m,k,d.formula (h.image hy),d.sym _ (h.image hy) (DD _ _ _ _) (Jac _ _ _)]
  ring

theorem speed_D_zero {t : ℝ} (nt : t ≠ 0) (hy : t • y ∈ ball 0 r) :
    grad g (exp b) (t • y) y y y=0 := by
  have e := h.variation hy (t • y)
  rw [grad_cube] at e
  exact (mul_eq_zero.mp (show t^3*grad g (exp b) (t • y) y y y=0 by linarith)).resolve_left
    (pow_ne_zero _ nt)

#print axioms coef_D
#print axioms variation
#print axioms speed_D_zero
end Spray.Family
end PC3461.Geodesic
end
