import OrderArea

/- An exact comparison mode y vanishing at the two ends and having
n interior zeros. The equation y'' + (n+1)(n+2)y/[x(r-x)] = 0 follows
from the Jacobi equation with first derivative coefficient 2q'. -/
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


def waveNumber (n : ℕ) := ((n:ℝ)+1)*(n+2)
def distance (n : ℕ) := 1/(7*waveNumber n)
def quad (r z : ℝ) := z*(r-z)

theorem waveNumber_pos (n : ℕ) : 0<waveNumber n := by unfold waveNumber; positivity
theorem distance_pos (n : ℕ) : 0<distance n := by unfold distance; have := waveNumber_pos n; positivity

theorem quad_d (r z : ℝ) : HasDerivAt (quad r) (r-2*z) z :=
  ((hasDerivAt_id' z).fun_mul ((hasDerivAt_id' z).const_sub r)).congr_deriv (by ring)

theorem quad_D {z : ℝ} (i : z ∈ segment u) :
    D 0 (extent u) (quad (extent u)) z=extent u-2*z :=
  (quad_d _ _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (pos u) z i)

theorem quadratic (u : Root) : Quadratic 0 (extent u) 1 (quad (extent u)) := by
  refine ⟨pos u,by unfold quad; fun_prop,fun _ i => mul_pos i.1 (sub_pos.mpr i.2),
    by simp [quad],by simp [quad],?_⟩
  intro z _
  refine ((((hasDerivAt_id' z).const_mul 2).const_sub (extent u)).congr_deriv
    (by ring : -((2:ℝ)*1) = -2*1)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => (quad_d _ y).deriv

structure Test (u : Root) (n : ℕ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (segment u)
  left : f 0=0
  right : f (extent u)=0
  eqn : ∀ x ∈ Ioo 0 (extent u), HasDerivAt (D 0 (extent u) f)
    (-(1/(7*distance n*(x*(extent u-x))))*f x) x
  fin : (Sturm.zeros 0 (extent u) f).Finite
  card : (Sturm.zeros 0 (extent u) f).ncard=n

theorem test (u : Root) (n : ℕ) : ∃ f, Test u n f := by
  let r := extent u
  let q := quad r
  have v := quadratic u
  have l : D 0 r q 0≠0 := by
    rw [quad_D (left_mem_Icc.mpr (pos u).le),mul_zero,sub_zero]
    exact (pos u).ne'
  have h : D 0 r q r≠0 := by
    rw [quad_D (right_mem_Icc.mpr (pos u).le)]
    linarith [pos u]
  obtain ⟨g,w,_,_,c,m,_⟩ := (exact_spectrum (k:=1) (n:=n) (μ:= -((n:ℝ)*(n+3)))
    v l h zero_lt_one).mpr (by push_cast; ring)
  let y := fun z => q z*g z
  have e : Sturm.zeros 0 r y=Sturm.zeros 0 r g := by
    ext z
    by_cases i : z ∈ Ioo 0 r
    · simp only [Sturm.zeros,mem_ofPred_eq,y,mul_eq_zero,(show q z≠0 from (v.pos z i).ne'),
        false_or]
    exact iff_of_false (fun j => i j.1) (fun j => i j.1)
  refine ⟨y,v.smooth.mul w.smooth,by simp [y,q,quad],by simp [y,q,quad,r],?_,e ▸ c,e ▸ m⟩
  intro z i
  have ddq : HasDerivAt (D 0 r q) (-2*1) z :=
    (v.acc z i).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem i).mono fun _ j => D_eq j)
  have d := (ddq.fun_mul (diff w.smooth i)).fun_add
    ((diff v.smooth i).fun_mul (diff (smooth_D v.ord w.smooth) i))
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.eventually_mem i] with x j
    exact (D_eq j).trans ((diff v.smooth j).fun_mul (diff w.smooth j)).deriv
  have t := w.eqn z i
  push_cast at t
  change _= -(1/(7*distance n*q z))*(q z*g z)
  have o := waveNumber_pos n
  have a : 0<q z := v.pos z i
  rw [distance]
  field_simp
  unfold waveNumber
  linear_combination t

#print axioms test
end Barrier
end PC3461.Nodal
end
