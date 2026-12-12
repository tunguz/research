import MatchLocalLogs

/- A quantitative estimate in the logarithmic coordinates of the two
positive axis values. Its error tends to zero as Q tends to zero. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
noncomputable section
namespace PC3461.Match
open AdSResponse AdSSection
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

namespace Local

def logData (a : Data) : Data := (Real.log a.1,Real.log a.2.1,a.2.2)
def expData (a : Data) : Data := (Real.exp a.1,Real.exp a.2.1,a.2.2)
def center (y : Param) : Input :=
  (0,Real.log y.2.1.1,Real.log y.2.1.2.1,y.2.1.2.2.1,y.1)
def error (c : ℝ) (y : Param) := 8/c*Real.sqrt y.2.1.2.2.2
def axisState (a : Data) : Param := (a.2.2.2,axis a)

variable {a : Data} {w : ℝ → S} {x c : ℝ}

theorem exp_log (h : positive a) : expData (logData a)=a := by
  simp [expData,logData,Real.exp_log h.1,Real.exp_log h.2.1]

theorem Short.estimate (h : Short a w x c) (hc : c ≤ 1) :
    dist (center (a.2.2.2,w x)) (x,logData a) ≤ error c (a.2.2.2,w x) := by
  have ci := h.coef
  have t := h.root_pos ⟨h.time,le_rfl⟩
  have d : Q w x ≤ root w x := by
    rw [← h.square (right_mem_Icc.mpr h.time.le)]
    nlinarith [h.tiny]
  have e : 4*x ≤ 8/c*root w x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ci]
    linarith [h.length_area]
  have b := h.slope_bound (left_mem_Icc.mpr h.time.le)
  rw [sub_zero,show R w 0=a.2.2.1 by simp [R,h.start,axis]] at b
  simp only [center,logData,Prod.dist_eq,max_le_iff,dist_self,Real.dist_eq,zero_sub,abs_neg,
    abs_of_pos h.time]
  exact ⟨le_trans (by linarith [h.time]) e,h.deltaG,h.deltaP,b.trans e,
    le_trans (by linarith [h.time]) e⟩

theorem small_near (p : positive a) (hc : 0<c) (l : c<a.2.2.1) :
    ∀ᶠ y in 𝓝 (axisState a), Small c y.1 y.2 := by
  have g : 0<(axisState a).2.1.1 := p.1
  have b : 0<(axisState a).2.1.2.1 := p.2.1
  have m : ContinuousAt (fun z : Param => z.2.1.2.2.1) (axisState a) := by fun_prop
  have n : ContinuousAt (fun z : Param => 100*|z.2.2.1|) (axisState a) := by fun_prop
  have q : ContinuousAt (fun z : Param => 100*|z.2.2.1+z.2.2.2|) (axisState a) := by fun_prop
  have r : ContinuousAt (fun z : Param => 100*Real.sqrt z.2.1.2.2.2) (axisState a) := by fun_prop
  have s : ContinuousAt (fun z : Param =>
      100*(Real.sqrt z.2.1.2.2.2*(z.2.1.2.1/z.2.1.1))) (axisState a) := by
    fun_prop (disch := positivity)
  have t : ContinuousAt (fun z : Param =>
      100*(Real.sqrt z.2.1.2.2.2*(z.1/(z.2.1.1*z.2.1.2.1^2)))) (axisState a) := by
    fun_prop (disch := positivity)
  refine (m.eventually (lt_mem_nhds l)).and ((n.eventually (gt_mem_nhds ?_)).and
    ((q.eventually (gt_mem_nhds ?_)).and ((r.eventually (gt_mem_nhds ?_)).and
      ((s.eventually (gt_mem_nhds ?_)).and (t.eventually (gt_mem_nhds ?_))))))
  all_goals simpa only [axisState,axis,Real.sqrt_zero,zero_mul,mul_zero,abs_zero,add_zero] using hc

theorem center_cont (p : positive a) : ContinuousAt center (axisState a) := by
  have g : 0<(axisState a).2.1.1 := p.1
  have b : 0<(axisState a).2.1.2.1 := p.2.1
  unfold center
  fun_prop (disch := positivity)

#print axioms Short.estimate
#print axioms small_near
end Local
end PC3461.Match
end
