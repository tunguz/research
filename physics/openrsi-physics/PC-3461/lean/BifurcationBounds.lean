import BifurcationResult

/- Universal axis estimates in the unit-slope coordinate. The
third-derivative flux bounds the third jet by a fixed multiple of
the maximum second jet on a short interval. Two divided differences
then bound that maximum using only 0<G<1. -/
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

def radius : ℝ := 1/1024
def speedQ (u : Root) := derivWithin (Nodal.area u) (segment u)

variable (u : Root) {x : ℝ}

theorem radius_pos : 0<radius := by norm_num [radius]

theorem bounded (i : x ∈ segment u) : 0<Nodal.warp u x ∧ Nodal.warp u x<1 :=
  ⟨pg u i,NegativeBound.warp_lt (prof u).sys _ i⟩

theorem speed_cont : ContinuousOn (speedQ u) (segment u) :=
  ((smooth_q u).derivWithin (uniqueDiffOn_Icc (pos u)) (m:=∞) (by simp)).continuousOn

theorem speed_d (i : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (speedQ u) (-2+6*Nodal.warp u x) x := by
  refine (((prof u).sys.acc _ i).congr_deriv (by unfold Nodal.warp; ring)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.eventually_mem i] with y j
  exact derivWithin_of_mem_nhds (Icc_mem_nhds j.1 j.2)

theorem area_d (i : x ∈ Ioo 0 (extent u)) :
    HasDerivAt (Nodal.area u) (speedQ u x) x :=
  ((smooth_q u).differentiableOn (by simp) _ (Ioo_subset_Icc_self i)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds i.1 i.2)

theorem speed_estimate (i : x ∈ Ioc 0 (extent u)) : |speedQ u x-1|≤4*x := by
  have h : speedQ u 0=1 := (prof u).slope
  rw [← h]
  have l := NegativeEstimates.slope_bound (M:=4) i.1 ((speed_cont u).mono
    (Icc_subset_Icc le_rfl i.2)) (by
      intro y j
      have a : y ∈ Ioo 0 (extent u) := ⟨j.1,j.2.trans_le i.2⟩
      obtain ⟨p,q⟩ := bounded u (Ioo_subset_Icc_self a)
      exact ⟨_,speed_d u a,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  simpa only [sub_zero] using l

theorem extent_lower : 1/4<extent u := by
  obtain ⟨z,i,e⟩ := exists_hasDerivAt_eq_slope _ _ (pos u) (smooth_q u).continuousOn
    (fun _ j => area_d u j)
  have l := speed_estimate u (Ioo_subset_Ioc_self i)
  have a : Nodal.area u 0=0 := (prof u).sys.qa
  have b : Nodal.area u (extent u)=0 := (prof u).sys.qb
  rw [e,a,b] at l
  norm_num at l
  linarith [i.2]

theorem axis_mem (i : x ∈ Icc 0 radius) : x ∈ segment u :=
  ⟨i.1,i.2.trans ((by norm_num [radius] : radius≤1/4).trans (extent_lower u).le)⟩

theorem axis_in (i : x ∈ Ioc 0 radius) : x ∈ Ioo 0 (extent u) :=
  ⟨i.1,i.2.trans_lt ((by norm_num [radius] : radius<1/4).trans (extent_lower u))⟩

theorem area_size (i : x ∈ Ioc 0 radius) : x/2≤Nodal.area u x ∧ Nodal.area u x≤2*x := by
  obtain ⟨z,j,e⟩ := exists_hasDerivAt_eq_slope _ (speedQ u) i.1
    ((smooth_q u).continuousOn.mono (Icc_subset_Icc le_rfl (axis_in u i).2.le))
    (fun _ k => area_d u ⟨k.1,k.2.trans (axis_in u i).2⟩)
  obtain ⟨l,r⟩ := abs_le.mp (speed_estimate u ⟨j.1,(j.2.trans (axis_in u i).2).le⟩)
  have t : z<1/1024 := j.2.trans_le i.2
  rw [show Nodal.area u 0=0 from (prof u).sys.qa,sub_zero,sub_zero,eq_div_iff i.1.ne'] at e
  constructor <;> nlinarith [i.1]

theorem third_bound {M : ℝ} (b : 0≤M) (m : ∀ y ∈ Icc 0 radius, |jet 2 u y|≤M)
    (i : x ∈ Ioo 0 radius) : |jet 3 u x|≤320*M := by
  have l := axis_in u (Ioo_subset_Ioc_self i)
  have c : ContinuousOn (moment u) (segment u) :=
    ((smooth_q u).continuousOn.pow 3).mul (smooth_mode u).continuousOn
  have h := NegativeEstimates.slope_bound (M:=10*(2*x)^2*M) i.1
    (c.mono (Icc_subset_Icc le_rfl l.2.le)) (by
      intro y j
      have k : y ∈ Ioo 0 (extent u) := ⟨j.1,j.2.trans l.2⟩
      have o : y ∈ Ioc 0 radius := ⟨j.1,(j.2.trans i.2).le⟩
      have p : Nodal.area u y ≤ 2*x := by linarith [(area_size u o).2,j.2]
      refine ⟨_,dMoment u k,?_⟩
      rw [abs_mul,abs_mul,abs_pow,abs_of_pos (pq u k),abs_neg,
        abs_of_pos (by norm_num : (0:ℝ)<10)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pq u k).le p 2) (by norm_num)) (m y (Ioc_subset_Icc_self o))
        (abs_nonneg _) (by positivity))
  have y : Nodal.area u 0=0 := (prof u).sys.qa
  obtain ⟨g,v⟩ := bounded u (Ioo_subset_Icc_self l)
  have p := (area_size u (Ioo_subset_Ioc_self i)).1
  simp only [moment,Nodal.mode,y,zero_pow (by norm_num : 3≠0),zero_mul,sub_zero,
    abs_mul,abs_pow,abs_div,abs_of_pos (pq u l),abs_of_pos g] at h
  rw [← mul_div_assoc,div_le_iff₀ g] at h
  have t := (show 0<x from i.1)
  have u' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p 3)
    (abs_nonneg (jet 3 u x))
  apply le_of_mul_le_mul_left _ (pow_pos t 3)
  linarith [mul_le_of_le_one_right (show 0≤10*(2*x)^2*M*x by positivity) v.le]

#print axioms third_bound
end AxisBounds
end PC3461.Bifurcation
end
