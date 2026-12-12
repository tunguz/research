import OrderArea

/- The logarithmic derivative of a mode, combined with the area
coefficient, satisfies a Riccati inequality with a pointwise square
remainder. No change of independent variable is required. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Nodal
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

open scoped ContDiff
open Bifurcation.AxisBounds Sturm

namespace Barrier
variable {u : Root} {W f g : ℝ → ℝ} {n : ℕ} {s x : ℝ}


structure Mode (u : Root) (W : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ W (segment u)
  left : W 0≠0
  right : W (extent u)≠0
  eqn : ∀ x ∈ Ioo 0 (extent u), HasDerivAt (fun y => area u y ^ 4 * deriv W y)
      ((6-28*warp u x)*area u x ^ 3 * W x) x
  simple : ∀ x ∈ Ioo 0 (extent u), W x=0 → deriv W x≠0

def ratio (u : Root) (f : ℝ → ℝ) (x : ℝ) := D 0 (extent u) f x/f x
def field (u : Root) (W : ℝ → ℝ) (x : ℝ) :=
  (3:ℝ)/35*ratio u W x+2/5*ratio u (area u) x

theorem Mode.diff_ratio (h : Mode u W) (i : x ∈ Ioo 0 (extent u)) (k : W x≠0) :
    HasDerivAt (ratio u W)
      ((6-28*warp u x)/area u x-4*ratio u (area u) x*ratio u W x-ratio u W x^2) x := by
  have a := area_d u i
  have m := diff h.smooth i
  have d := diff (smooth_D (pos u) h.smooth) i
  have e : HasDerivAt (fun y => area u y^4 * D 0 (extent u) W y)
      ((6-28*warp u x)*area u x^3*W x) x := by
    apply (h.eqn x i).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem i] with y j
    rw [D_eq j]
  have z := ((a.fun_pow 4).fun_mul d).unique e
  have o := pq u i
  refine (d.fun_div m k).congr_deriv ?_
  unfold ratio
  change (D 0 (extent u) (D 0 (extent u) W) x * W x -
    D 0 (extent u) W x * D 0 (extent u) W x)/W x^2 =
    (6-28*warp u x)/area u x-4*(speedQ u x/area u x)*(D 0 (extent u) W x/W x)-
      (D 0 (extent u) W x/W x)^2
  field_simp
  push_cast at z
  apply mul_left_cancel₀ (pow_ne_zero 3 o.ne')
  linear_combination W x*z

theorem area_ratio (i : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (ratio u (area u))
      ((-2+6*warp u x)/area u x-ratio u (area u) x^2) x := by
  refine ((speed_d u i).fun_div (area_d u i) (pq u i).ne').congr_deriv ?_
  change _= (-2+6*warp u x)/area u x-(speedQ u x/area u x)^2
  field_simp [(pq u i).ne']

theorem Mode.riccati (h : Mode u W) (i : x ∈ Ioo 0 (extent u)) (k : W x≠0) :
    HasDerivAt (field u W) (-(field u W x)^2-2/(7*area u x)-
      6/1225*(4*ratio u W x+7*ratio u (area u) x)^2) x := by
  refine (((h.diff_ratio i k).const_mul (3/35)).fun_add ((area_ratio i).const_mul (2/5))).congr_deriv ?_
  unfold field
  field_simp [(pq u i).ne']
  ring

theorem Mode.strict (h : Mode u W) (i : x ∈ Ioo 0 (extent u)) (k : W x≠0)
    (p : 0<s) (l : threshold s≤u.val.2.2) :
    deriv (field u W) x< -(field u W x)^2-1/(7*s*(x*(extent u-x))) := by
  have a := parabolic p l i
  have v : 1/(7*s*(x*(extent u-x))) < 2/(7*area u x) := by
    rw [div_lt_div_iff₀ (mul_pos (by positivity) (mul_pos i.1 (sub_pos.mpr i.2)))
      (mul_pos (by norm_num) (pq u i))]
    linarith only [a]
  rw [(h.riccati i k).deriv]
  linarith only [v,sq_nonneg (4*ratio u W x+7*ratio u (area u) x)]

#print axioms Mode.riccati
#print axioms Mode.strict
end Barrier
end PC3461.Nodal
end
