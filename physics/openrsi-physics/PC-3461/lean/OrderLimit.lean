import OrderWeighted

/- The linear mode equation persists on the whole regular closure,
even at affine limits where the original unnormalized mode is zero. -/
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
variable {u : Root} {x : ℝ}

private theorem normalized_balance (h : nonlinear u) (i : x ∈ segment u) :
    area u x*derivWithin (weighted u) (segment u) x +
    3*derivWithin (area u) (segment u) x*weighted u x = -10*curvature u x := by
  have e : EqOn (weighted u) (fun t => mode u t/defect u) (segment u) :=
    fun _ m => weighted_live h m
  have d := (((smooth_mode u).differentiableOn (by simp) _ i).hasDerivWithinAt.div_const
    (defect u)).derivWithin (uniqueDiffOn_Icc (pos u) _ i)
  have j := balance u i
  dsimp only at j
  rw [derivWithin_congr e (e i),d,weighted_live h i,curvature_live h i]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,j,mul_div_assoc]

theorem limit_balance (b : u ∈ regularClosure) :
    EqOn (fun t => area u t*derivWithin (weighted u) (segment u) t +
      3*derivWithin (area u) (segment u) t*weighted u t)
      (fun t => -10*curvature u t) (segment u) := by
  have cd := ((smooth_q u).derivWithin (uniqueDiffOn_Icc (pos u)) (m:=∞) (by simp)).continuousOn
  have cm := ((smooth_weighted b).derivWithin (uniqueDiffOn_Icc (pos u))
    (m:=∞) (by simp)).continuousOn
  refine EqOn.of_subset_closure (s:=Ioo 0 (extent u)) ?_ (((smooth_q u).continuousOn.mul cm).add
    ((continuousOn_const.mul cd).mul (smooth_weighted b).continuousOn))
    (continuousOn_const.mul (smooth_curvature b).continuousOn) Ioo_subset_Icc_self
    (by rw [closure_Ioo (pos u).ne]; exact Subset.rfl)
  intro x i
  have := approaching b
  have w := extends_weighted u (Ioo_subset_Icc_self i)
  have q := extends_area u i
  have c := extends_curvature u (Ioo_subset_Icc_self i)
  have l := ((q.interior b i).mul (w.next.interior b i)).add
    ((tendsto_const_nhds (x:=(3:ℝ)) |>.mul (q.next.interior b i)).mul (w.interior b i))
  have r := (tendsto_const_nhds (x:=(-10:ℝ))).mul (c.interior b i)
  exact tendsto_nhds_unique_of_eventuallyEq l r ((approach_inside i).mono fun _ k =>
    normalized_balance k.2 (Ioo_subset_Icc_self k.1))

theorem limit_balance_open (b : u ∈ regularClosure) (i : x ∈ Ioo 0 (extent u)) :
    area u x*deriv (weighted u) x + 3*deriv (area u) x*weighted u x = -10*curvature u x := by
  have m : segment u ∈ 𝓝 x := Icc_mem_nhds i.1 i.2
  simpa only [derivWithin_of_mem_nhds m] using limit_balance b (Ioo_subset_Icc_self i)

theorem limit_sturm (b : u ∈ regularClosure) (h : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (fun y => area u y ^ 4 * deriv (weighted u) y)
      ((6-28*warp u x)*area u x ^ 3 * weighted u x) x := by
  have m : segment u ∈ 𝓝 x := Icc_mem_nhds h.1 h.2
  have q := ((smooth_q u).contDiffAt m).differentiableAt (by simp)
  have w := ((smooth_weighted b).contDiffAt m).differentiableAt (by simp)
  have r : HasDerivAt (deriv (area u)) (-2+6*warp u x) x :=
    ((prof u).sys.acc x h).congr_deriv (by unfold warp; ring)
  let f := fun y => area u y ^ 3 *
    (-10*curvature u y - 3*deriv (area u) y*weighted u y)
  have e : (fun y => area u y ^ 4 * deriv (weighted u) y) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with y hy
    unfold f
    rw [← limit_balance_open b hy]
    ring
  have d := (q.hasDerivAt.fun_pow 3).fun_mul (((curvature_d b h).const_mul (-10)).fun_sub
    ((r.const_mul 3).fun_mul w.hasDerivAt))
  refine (d.congr_deriv ?_).congr_of_eventuallyEq e
  change 3*area u x ^ 2*deriv (area u) x *
    (-10*curvature u x - 3*deriv (area u) x*weighted u x) + area u x ^ 3 *
    (-10*(warp u x*weighted u x) - (3*(-2+6*warp u x)*weighted u x +
      (3*deriv (area u) x)*deriv (weighted u) x)) = _
  rw [← limit_balance_open b h]
  ring

#print axioms limit_balance
#print axioms limit_sturm
end PC3461.Nodal
end
