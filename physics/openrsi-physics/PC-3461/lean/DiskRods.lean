import DiskGerm

/- Identify the exact rod lengths used on the two solid tori. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open Global

def scale (a : Space) (s : ℝ) :=
  2*a.G (-s)*Real.sqrt (a.P (-s))/slope s a.Q

def rod (a : Space) (s : ℝ) := axisVector (scale a s) (a.ω (-s))

variable {a : Space} {s : ℝ}

theorem scale_pos (a : Space) (hs : s^2 = 1) : 0 < scale a s := by
  have g := a.model.pg _ (endpoint hs)
  have p := a.model.pp _ (endpoint hs)
  have d := (start a.model hs).1
  unfold scale
  positivity

theorem scale_sq (a : Space) (hs : s^2 = 1) :
    scale a s ^2 * (slope s a.Q / (a.G (-s) * a.P (-s))) = 4*a.G (-s)/slope s a.Q := by
  have g := a.model.pg _ (endpoint hs)
  have p := a.model.pp _ (endpoint hs)
  have d := (start a.model hs).1
  rw [scale,div_pow,mul_pow,Real.sq_sqrt p.le]
  field_simp
  norm_num

theorem distinct (h : Twisted a) (hs : s^2 = 1) : a.ω (-s) ≠ a.ω s := by
  rcases sq_eq_one_iff.mp hs with e|e <;> subst s
  · exact h.axis.twist.ne
  · simpa only [neg_neg] using h.axis.twist.ne'

theorem regular_rod (h : Twisted a) (hs : s^2 = 1) :
    RegularAxis (-1) 1 (-s) a.data (rod a s) := by
  have he := endpoint hs
  have hq := (start a.model hs).2
  have g := a.model.pg _ he
  have p := a.model.pp _ he
  let D := fun x => a.Q x/a.G x
  have hd : D (-s) = 0 := by simp [D,hq]
  have dq := ((a.model.cq.differentiableOn (by simp)) _ he).hasDerivWithinAt
  have dg := ((a.model.cg.differentiableOn (by simp)) _ he).hasDerivWithinAt
  have e : derivWithin D I (-s) = derivWithin a.Q I (-s)/a.G (-s) := by
    rw [(dq.fun_div dg g.ne').derivWithin (uniqueDiffOn_Icc a.model.ordered _ he),hq]
    field_simp
    ring
  change RegularAxis (-1) 1 (-s) (horizonData a.G a.P D a.ω)
    (axisVector (scale a s) (a.ω (-s)))
  refine ⟨?_,?_,?_⟩
  · simp only [horizonData,hd,zero_div,add_zero]
    exact add_pos_of_pos_of_nonneg p (mul_nonneg p.le (sq_nonneg _))
  · funext i
    fin_cases i <;>
      simp [horizonData, OrbitData.gram, axisVector, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two, hd] <;> ring
  · rw [h.axis.det_deriv he,h.axis.norm_deriv he hd,e,scale,div_pow,mul_pow,Real.sq_sqrt p.le]
    have d := (start a.model hs).1.ne'
    unfold slope at *
    have dq0 := left_ne_zero_of_mul d
    rw [mul_pow (derivWithin a.Q _ _) s,hs]
    field_simp
    ring

theorem twisting (h : Twisted a) : LensRods.Twisting a.data (rod a 1) (rod a (-1)) := by
  have u := scale_pos a (show (1:ℝ)^2 = 1 by norm_num)
  have v := scale_pos a (show (-1:ℝ)^2 = 1 by norm_num)
  refine ⟨regular_rod h (by norm_num),?_,u,v,?_⟩
  · simpa only [neg_neg] using regular_rod h (show (-1:ℝ)^2 = 1 by norm_num)
  · change 0 < -a.ω (-1)*scale a 1*scale a (-1)-scale a 1*(-a.ω (- -1)*scale a (-1))
    rw [neg_neg]
    convert mul_pos (mul_pos u v) (sub_pos.mpr h.axis.twist) using 1
    ring

#print axioms scale_sq
#print axioms twisting
end PC3461.Disk
end
