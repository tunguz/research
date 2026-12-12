import BifurcationProfiles

/- Relative to uniform convergence of fixed-interval G alone, the left
slope of Q is Lipschitz. Thus any fixed small volume coordinate varies
continuously in the fixed interval, and G there is continuous as well. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod
open Nodal
open scoped ContDiff

namespace AxisBounds

def scaledQ (u : Root) := derivWithin (fixedQ u) Global.I
def observed (u : Root) := comap profile (𝓝 (profile u))

variable (u : Root) {x : ℝ}

theorem scaledQ_cont : ContinuousOn (scaledQ u) Global.I :=
  ((fixed u).1.cq.derivWithin (uniqueDiffOn_Icc (fixed u).1.ordered) (m:=∞) (by simp)).continuousOn

theorem fixedQ_d (i : x ∈ Global.J) : HasDerivAt (fixedQ u) (scaledQ u x) x :=
  ((fixed u).1.cq.differentiableOn (by simp) _ (Ioo_subset_Icc_self i)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds i.1 i.2)

theorem scaledQ_d (i : x ∈ Global.J) : HasDerivAt (scaledQ u) (-2+6*fixedG u x) x := by
  refine (((fixed u).1.acc _ i).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.eventually_mem i] with y j
  exact derivWithin_of_mem_nhds (Icc_mem_nhds j.1 j.2)

theorem slope_error (v : Root) :
    |slope₀ u-slope₀ v|≤12*dist (profile u) (profile v) := by
  obtain ⟨z,i,e⟩ := exists_hasDerivAt_eq_slope _ _ (fixed u).1.ordered
    ((fixed u).1.cq.continuousOn.sub (fixed v).1.cq.continuousOn)
    (fun _ j => (fixedQ_d u j).fun_sub (fixedQ_d v j))
  simp only [Pi.sub_apply,(fixed u).1.qa,(fixed u).1.qb,(fixed v).1.qa,(fixed v).1.qb,sub_self,zero_div] at e
  have k : Icc (-1:ℝ) z ⊆ Global.I := Icc_subset_Icc_right i.2.le
  have d := NegativeEstimates.slope_bound (M:=6*dist (profile u) (profile v)) i.1
    (((scaledQ_cont u).sub (scaledQ_cont v)).mono k) (by
      intro y j
      have t : y ∈ Global.J := ⟨j.1,j.2.trans i.2⟩
      refine ⟨6*(fixedG u y-fixedG v y),((scaledQ_d u t).fun_sub (scaledQ_d v t)).congr_deriv
        (by ring),?_⟩
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6),← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        (ContinuousMap.dist_apply_le_dist (f:=profile u) (g:=profile v) ⟨y,Ioo_subset_Icc_self t⟩)
          (by norm_num))
  have a : scaledQ u (-1)=slope₀ u := (fixed u).2
  have b : scaledQ v (-1)=slope₀ v := (fixed v).2
  simp only [Pi.sub_apply,a,b,e,zero_sub,abs_neg] at d
  linarith [mul_le_mul_of_nonneg_left i.2.le (dist_nonneg (x:=profile u) (y:=profile v))]

theorem observed_profile : Tendsto profile (observed u) (𝓝 (profile u)) :=
  tendsto_comap

theorem observed_slope : Tendsto slope₀ (observed u) (𝓝 (slope₀ u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  filter_upwards [Metric.tendsto_nhds.mp (observed_profile u) (ε/12) (by positivity)]
    with v i
  rw [Real.dist_eq]
  linarith [slope_error v u]

def locate (i : x ∈ Icc 0 radius) (v : Root) : Global.I :=
  ⟨slope₀ v*x-1,by
    have l := mul_nonneg (slope₀_pos v).le i.1
    have m := axis_mem v i
    have d : slope₀ v*x≤2 := by
      rw [slope₀,div_mul_eq_mul_div,div_le_iff₀ (pos v)]
      exact mul_le_mul_of_nonneg_left m.2 (by norm_num)
    constructor <;> linarith⟩

theorem locate_read (i : x ∈ Icc 0 radius) : profile u (locate i u)=Nodal.warp u x := by
  change Nodal.warp u (here u (slope₀ u*x-1))=_
  rw [here,sub_add_cancel,mul_div_cancel_left₀ _ (slope₀_pos u).ne']

theorem observed_warp (i : x ∈ Icc 0 radius) :
    Tendsto (fun v => Nodal.warp v x) (observed u) (𝓝 (Nodal.warp u x)) := by
  have r : Tendsto (locate i) (observed u) (𝓝 (locate i u)) := by
    apply tendsto_subtype_rng.mpr
    exact ((observed_slope u).mul_const x).sub_const 1
  have q : Continuous (fun z : C(Global.I,ℝ) × Global.I => z.1 z.2) := by fun_prop
  have j := (q.tendsto (profile u,locate i u)).comp ((observed_profile u).prodMk_nhds r)
  simpa only [Function.comp_def,locate_read] using j

#print axioms slope_error
#print axioms observed_warp
end AxisBounds
end PC3461.Bifurcation
end
