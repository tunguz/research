import ZeroDirectRows

/- Propagate the direct cap test without differentiating a nonsmooth
maximum. All six linear margins are nondecreasing until a first exit. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Direct

variable {X Y Z W : ℝ → ℝ} {w₀ w c : ℝ}

private theorem increase {f : ℝ → ℝ} (hw : w₀ ≤ w)
    (cont : ContinuousOn f (Ici w₀))
    (der : ∀ x ∈ Ioo w₀ w, ∃ v, HasDerivAt f v x ∧ 0 ≤ v) : f w₀ ≤ f w := by
  have mon : MonotoneOn f (Icc w₀ w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ..) (cont.mono Icc_subset_Ici_self) ?_ ?_
    · rw [interior_Icc]
      intro a ha
      obtain ⟨_,h,_⟩ := der a ha
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro a ha
      obtain ⟨_,h,k⟩ := der a ha
      rwa [h.deriv]
  exact mon (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw) hw

private theorem preserve (hw : w₀ ≤ w) (hc : 0 ≤ c)
    (hx : ContinuousOn X (Ici w₀)) (hh : ContinuousOn W (Ici w₀))
    (init : c*|X w₀| < W w₀)
    (hs : ∀ a ∈ Ioo w₀ w, ∃ x v, HasDerivAt X x a ∧ HasDerivAt W v a ∧ c*|x| ≤ v) :
    c*|X w| < W w := by
  have both (k : ℝ) (he : |k| = c) : k*X w < W w := by
    have inc : W w₀ - k*X w₀ ≤ W w - k*X w := by
      refine increase (f := fun a => W a - k*X a) hw (hh.sub (hx.const_mul k)) ?_
      intro a ha
      obtain ⟨x,v,dx,dv,m⟩ := hs a ha
      refine ⟨_,dv.fun_sub (dx.const_mul k),sub_nonneg.mpr ?_⟩
      exact (le_abs_self _).trans (by rwa [abs_mul,he])
    have base := le_abs_self (k*X w₀)
    rw [abs_mul,he] at base
    linarith only [base,init,inc]
  have hp := both c (abs_of_nonneg hc)
  have hn := both (-c) (by rw [abs_neg, abs_of_nonneg hc])
  rw [← abs_of_nonneg hc, ← abs_mul]
  exact abs_lt.mpr ⟨by linarith only [hn],hp⟩

/-- The reference cap is in the indicated box at every point on the
right ray. The four tangent equations are at fixed t = b⁻². -/
structure Ray (X Y Z W : ℝ → ℝ) (w₀ : ℝ) : Prop where
  step : ∀ w ≥ w₀, ∃ t G a d h, Box t G a d h ∧
    HasDerivAt X (rx t G a (X w) (Y w)) w ∧
    HasDerivAt Y (ry t G a d (X w) (Y w) (Z w)) w ∧
    HasDerivAt Z (rz t G d h (X w) (Z w) (W w)) w ∧
    HasDerivAt W (rw₀ t G h (X w) (W w)) w
  axis : Tendsto W atTop (𝓝 0)

namespace Ray

theorem control (r : Ray X Y Z W w₀) (hw : w₀ ≤ w) (he : width (X w) (Y w) (Z w) < W w) :
    ∃ x y z v, HasDerivAt X x w ∧ HasDerivAt Y y w ∧ HasDerivAt Z z w ∧ HasDerivAt W v w ∧
      2*W w ≤ v ∧ width x y z ≤ v := by
  obtain ⟨t,G,a,d,h,b,hx,hy,hz,hv⟩ := r.step w hw
  have e := b.expand he
  have p : 0 < W w := lt_of_le_of_lt (le_max_of_le_left (by positivity)) he
  exact ⟨_,_,_,_,hx,hy,hz,hv,e,(b.rows he).trans (by linarith only [p,e])⟩

set_option maxHeartbeats 1200000 in
theorem upper (r : Ray X Y Z W w₀) : W w₀ ≤ width (X w₀) (Y w₀) (Z w₀) := by
  by_contra! he
  have hc : ContinuousOn X (Ici w₀) ∧ ContinuousOn Y (Ici w₀) ∧
      ContinuousOn Z (Ici w₀) ∧ ContinuousOn W (Ici w₀) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro w hw <;>
      obtain ⟨_,_,_,_,_,_,hx,hy,hz,hv⟩ := r.step w hw
    · exact hx.continuousAt.continuousWithinAt
    · exact hy.continuousAt.continuousWithinAt
    · exact hz.continuousAt.continuousWithinAt
    · exact hv.continuousAt.continuousWithinAt
  obtain ⟨cx,cy,cz,cw⟩ := hc
  have cb : ContinuousOn (fun w => width (X w) (Y w) (Z w)) (Ici w₀) :=
    (cx.abs.const_mul 12).sup ((cy.abs.const_mul (3/2)).sup (cz.abs.const_mul (3/5)))
  have always (a : ℝ) (ha : w₀ ≤ a) : width (X a) (Y a) (Z a) < W a := by
    by_contra! bad
    let S := {w | w ∈ Ici w₀ ∧ W w ≤ width (X w) (Y w) (Z w)}
    have closed : IsClosed S := isClosed_Ici.isClosed_le cw cb
    have least := closed.isLeast_csInf ⟨a,ha,bad⟩ ⟨w₀, fun _ hi => hi.1⟩
    have hfirst : w₀ ≤ sInf S := least.1.1
    have start (t : ℝ) (ht : t ∈ Ioo w₀ (sInf S)) : width (X t) (Y t) (Z t) < W t := by
      by_contra! hn
      exact (not_le.mpr ht.2) (least.2 ⟨ht.1.le,hn⟩)
    have hp := least.1.2
    obtain ⟨ex,eyz⟩ := max_lt_iff.mp he
    obtain ⟨ey,ez⟩ := max_lt_iff.mp eyz
    apply (not_lt.mpr hp)
    refine max_lt (preserve hfirst (by norm_num) cx cw ex ?_)
      (max_lt (preserve hfirst (by norm_num) cy cw ey ?_) (preserve hfirst (by norm_num) cz cw ez ?_))
    all_goals
      intro t ht
      obtain ⟨x,y,z,v,dx,dy,dz,dv,_,m⟩ := r.control ht.1.le (start t ht)
      obtain ⟨mx,myz⟩ := max_le_iff.mp m
      obtain ⟨my,mz⟩ := max_le_iff.mp myz
    · exact ⟨x,v,dx,dv,mx⟩
    · exact ⟨y,v,dy,dv,my⟩
    · exact ⟨z,v,dz,dv,mz⟩
  have init : 0 < W w₀ := lt_of_le_of_lt (le_max_of_le_left (by positivity)) he
  obtain ⟨a,ha,lt⟩ := ((eventually_ge_atTop w₀).and (r.axis.eventually_lt_const init)).exists
  apply not_le.mpr lt
  refine increase ha cw ?_
  intro t ht
  have hit := always t ht.1.le
  have p : 0 < W t := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hit
  obtain ⟨_,_,_,v,_,_,_,dv,hv,_⟩ := r.control ht.1.le hit
  exact ⟨v,dv,by linarith only [p,hv]⟩

theorem flip (r : Ray X Y Z W w₀) : Ray (-X) (-Y) (-Z) (-W) w₀ := by
  constructor
  · intro w hw
    obtain ⟨t,G,a,d,h,b,hx,hy,hz,hv⟩ := r.step w hw
    refine ⟨t,G,a,d,h,b,hx.neg.congr_deriv ?_,hy.neg.congr_deriv ?_,
      hz.neg.congr_deriv ?_,hv.neg.congr_deriv ?_⟩ <;>
      simp only [rx,ry,rz,rw₀,Pi.neg_apply] <;> ring
  · change Tendsto (fun w => -W w) atTop (𝓝 0)
    simpa only [neg_zero] using r.axis.neg

theorem tangent (r : Ray X Y Z W w₀) :
    |W w₀| ≤ 12 * max (|X w₀|) (max (|Y w₀|/8) (|Z w₀|/20)) := by
  have hn := r.flip.upper
  simp only [width, Pi.neg_apply, abs_neg] at hn
  have h : |W w₀| ≤ width (X w₀) (Y w₀) (Z w₀) := abs_le.mpr ⟨neg_le.mp hn,r.upper⟩
  apply h.trans
  let M := max (|X w₀|) (max (|Y w₀|/8) (|Z w₀|/20))
  have hx : |X w₀| ≤ M := le_max_left ..
  have hy : |Y w₀|/8 ≤ M := le_max_of_le_right (le_max_left ..)
  have hz : |Z w₀|/20 ≤ M := le_max_of_le_right (le_max_right ..)
  change width (X w₀) (Y w₀) (Z w₀) ≤ 12*M
  exact max_le (by linarith only [hx]) (max_le (by linarith only [hy]) (by linarith only [hz]))

/-- The strict return inequality checked by the C++ driver contradicts
a regular cap tangent. The multiplier u may have either sign. -/
theorem obstruction (r : Ray X Y Z W w₀) {b h u du dv : ℝ}
    (ratio : b*dv-h*du = u*W w₀) :
    0 ≤ b*dv-h*du + 12*|u| * max (|X w₀|) (max (|Y w₀|/8) (|Z w₀|/20)) := by
  have hu := mul_le_mul_of_nonneg_left r.tangent (abs_nonneg u)
  have he := neg_abs_le (u*W w₀)
  rw [abs_mul] at he
  rw [ratio]
  linarith only [hu,he]

end Ray

#print axioms Ray.control
#print axioms Ray.upper
#print axioms Ray.tangent
#print axioms Ray.obstruction
end PC3461.Projection.Zero.Direct
