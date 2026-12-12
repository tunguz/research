import OrderRiccati
import OrderTest

/- The Picone comparison function increases strictly on each interval
where both modes are nonzero. At either endpoint a factor f² removes
the possible simple pole, including at an axis. -/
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


def comparison (u : Root) (W f : ℝ → ℝ) (z : ℝ) :=
  f z*D 0 (extent u) f z-field u W z*f z^2

theorem continuous_at_zero (i : x ∈ segment u)
    (a : ContDiffOn ℝ ∞ f (segment u)) (b : ContDiffOn ℝ ∞ g (segment u))
    (z : f x=0) (l : g x=0 → D 0 (extent u) g x≠0) :
    ContinuousWithinAt (fun y => ratio u g y*f y^2) (segment u) x := by
  have d := (smooth_D (pos u) b).continuousOn x i
  by_cases k : g x=0
  · have v := hasDerivWithinAt_iff_tendsto_slope.mp
      ((a.differentiableOn (by simp) x i).hasDerivWithinAt)
    have w := hasDerivWithinAt_iff_tendsto_slope.mp
      ((b.differentiableOn (by simp) x i).hasDerivWithinAt)
    have p := d.mono (sdiff_subset (t:={x}))
    have q := (a.continuousOn x i).mono (sdiff_subset (t:={x}))
    have h := ((p.mul q).tendsto).mul (v.div w (l k))
    rw [← continuousWithinAt_sdiff_self,ContinuousWithinAt]
    simp only [Pi.mul_apply,Pi.div_apply,z,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0)] at h ⊢
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with y j
    have e : y≠x := j.2
    simp only [ratio,slope_def_field,z,k,sub_zero]
    by_cases o : g y=0
    · simp [o]
    field_simp
  exact (d.div (b.continuousOn x i) k).mul ((a.continuousOn x i).pow 2)

theorem Mode.at_zero (h : Mode u W) (b : Test u n f) (i : x ∈ segment u) (z : f x=0) :
    ContinuousWithinAt (comparison u W f) (segment u) x := by
  have d : W x=0 → D 0 (extent u) W x≠0 := by
    intro e
    have j : x ∈ Ioo 0 (extent u) :=
      ⟨i.1.lt_of_ne (fun k => h.left ((congrArg W k).trans e)),
       i.2.lt_of_ne (fun k => h.right ((congrArg W k.symm).trans e))⟩
    exact (D_eq j).trans_ne (h.simple x j e)
  have v : area u x=0 → D 0 (extent u) (area u) x≠0 := by
    intro e
    rcases i.1.eq_or_lt with rfl|l
    · exact (prof u).sys.la.ne'
    rcases i.2.eq_or_lt with rfl|r
    · exact (prof u).sys.lb.ne
    exact ((pq u ⟨l,r⟩).ne' e).elim
  have a := continuous_at_zero i b.smooth h.smooth z d
  have r := continuous_at_zero i b.smooth (smooth_q u) z v
  have y := (b.smooth.continuousOn x i).mul ((smooth_D (pos u) b.smooth).continuousOn x i)
  have e : comparison u W f=(fun t => f t*D 0 (extent u) f t-
      (3/35*(ratio u W t*f t^2)+2/5*(ratio u (area u) t*f t^2))) := by
    funext t
    unfold comparison field
    ring
  rw [e]
  exact y.sub ((continuousWithinAt_const.mul a).add (continuousWithinAt_const.mul r))

theorem Mode.increase (h : Mode u W) (b : Test u n f) (l : threshold (distance n)≤u.val.2.2)
    (i : x ∈ Ioo 0 (extent u)) (k : W x≠0) (z : f x≠0) :
    DifferentiableAt ℝ (comparison u W f) x ∧ 0<deriv (comparison u W f) x := by
  have a := diff b.smooth i
  have d := (a.fun_mul (b.eqn _ i)).fun_sub
    ((h.riccati i k).differentiableAt.hasDerivAt.fun_mul (a.fun_pow 2))
  refine ⟨d.differentiableAt,?_⟩
  unfold comparison
  rw [d.deriv]
  simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  have c := mul_lt_mul_of_pos_right (h.strict i k (distance_pos n) l) (sq_pos_of_ne_zero z)
  linarith only [c,sq_nonneg (D 0 (extent u) f x-field u W x*f x)]

#print axioms Mode.at_zero
#print axioms Mode.increase
end Barrier
end PC3461.Nodal
end
