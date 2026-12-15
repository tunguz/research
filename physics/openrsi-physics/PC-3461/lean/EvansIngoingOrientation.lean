import EvansIngoingMetric

/-! Orientation of the advanced chart relative to the nonrotating
Kerr clock T = τ/ω. Its gradient is timelike in the exterior. The
inward coordinate ray is null and has increasing T. At y=0 it pairs
negatively with the null generator ∂ᵥ. The additive origin of the
tortoise coordinate is arbitrary. -/
open Set Filter Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace PC3461.Evans.Future
open Symbol

theorem clock_timelike (p : Domain) : inverse p 0 0 / Kerr.ω^2 < 0 := by
  have hr := p.hr
  have hw := Kerr.ω_pos
  norm_num [inverse,metInv,Den.val,Scalar.val_nat 125 p,Scalar.val_nat 350 p,
    Scalar.val_nat 1176 p]
  rw [neg_div,neg_lt_zero]
  positivity

theorem pole_pos {y : ℝ} (hy : 0 < y) : 0 < pole y :=
  div_pos (speed_pos (by linarith)) (pow_pos hy 2)

def tortoiseSlope (y : ℝ) :=
  Real.sqrt (Kerr.H Kerr.mass Kerr.spin (Kerr.R y)) /
    (2 * (Kerr.R y)^2 * Kerr.Δ Kerr.mass Kerr.spin (Kerr.R y))

theorem tortoise_eq {y : ℝ} (hy : 0 < y) :
    pole y / Kerr.ω = tortoiseSlope y := by
  have hm : -1 < y := by linarith
  have ht : 0 ≤ tortoiseSlope y := by
    have := Kerr.exterior hy
    unfold tortoiseSlope
    positivity
  have hp := div_pos (pole_pos hy) Kerr.ω_pos
  refine (sq_eq_sq₀ hp.le ht).mp ?_
  rw [tortoiseSlope,pole,div_pow,div_pow,speed_sq hm,Kerr.ω_sq,
    div_pow,Kerr.fibre hy.le,Kerr.R_sq hy.le,Kerr.extremal hy.le,
    Real.sq_sqrt (by unfold Kerr.s; positivity)]
  unfold D A X Kerr.s
  field_simp
  ring

theorem tortoise_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun r => time r / Kerr.ω) (tortoiseSlope y) y := by
  rw [← tortoise_eq hy]
  exact (time_deriv hy).div_const Kerr.ω

theorem azimuth_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun r => time r - angle r)
      (Kerr.Ω Kerr.mass Kerr.spin (Kerr.R y) * tortoiseSlope y) y := by
  refine ((time_deriv hy).sub (angle_deriv hy)).congr_deriv ?_
  rw [Kerr.rotation hy.le,← tortoise_eq hy]
  have hw := Kerr.ω_pos
  unfold twist D X Kerr.s
  field_simp
  ring

theorem time_at_horizon : Tendsto time (𝓝[>] 0) atBot := by
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity
  have h := (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hc)).atBot_add_atBot
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hb)
  have hs := regularTime_smooth.continuousOn.continuousAt
    (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))
  exact h.atBot_add hs.continuousWithinAt

def stationaryClock (v y : ℝ) := (v-time y) / Kerr.ω

theorem clock_at_horizon (v : ℝ) : Tendsto (stationaryClock v) (𝓝[>] 0) atTop := by
  have h := time_at_horizon.const_mul_atBot_of_neg (by norm_num : (-1:ℝ) < 0)
  simpa only [neg_one_mul,← sub_eq_add_neg,stationaryClock] using!
    (tendsto_atTop_add_const_left _ v h).atTop_div_const Kerr.ω_pos

theorem inward_null {x : Coord} (hx : x ∈ chartInterior) :
    advancedMetric x 4 4 = 0 ∧
      HasDerivAt (fun l => stationaryClock (x 0) (x 4-l)) (pole (x 4) / Kerr.ω) 0 ∧
      0 < pole (x 4) / Kerr.ω := by
  refine ⟨rfl,?_,div_pos (pole_pos hx.1) Kerr.ω_pos⟩
  have ht : HasDerivAt time (pole (x 4)) (x 4 - 0) := by rw [sub_zero]; exact time_deriv hx.1
  refine (((ht.scomp 0 ((hasDerivAt_id' (0:ℝ)).const_sub (x 4))).const_sub (x 0)).div_const
    Kerr.ω).congr_deriv ?_
  simp

theorem null_generator {x : Coord} (hx : x ∈ collar) (hy : x 4 = 0) :
    advancedMetric x 0 0 = 0 ∧ advancedMetric x 4 4 = 0 ∧ -advancedMetric x 0 4 < 0 := by
  refine ⟨?_,rfl,neg_neg_of_pos (advanced_cross hx).1⟩
  norm_num [advancedMetric,form,hy,twist,X]

#print axioms clock_timelike
#print axioms tortoise_deriv
#print axioms azimuth_deriv
#print axioms clock_at_horizon
#print axioms inward_null
#print axioms null_generator
end PC3461.Evans.Future
