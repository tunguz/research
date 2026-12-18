import ZeroStripPrimitive

/- D is the variation of the log scale at fixed b. I is the primitive
of the positive coefficient 6t/H² in logarithmic time. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Strip
open Direct (H)

def residual (τ m : ℝ) := 6/(hmin τ)^2 * (coeff τ*m*second τ 0)
def bound (c t : ℝ) := 6*t/(1+c*t)

variable {T G a d h X Y Z W I D : ℝ → ℝ} {w₀ w τ i L : ℝ}

structure LogData (T G X I D : ℝ → ℝ) (w₀ i L : ℝ) : Prop where
  initial : I w₀ = 0
  di : ∀ w ≥ w₀, HasDerivAt I (6*T w/H (T w) (G w)^2) w
  dd : ∀ w ≥ w₀, HasDerivAt D (-(6*T w/H (T w) (G w)^2)*X w) w
  qt : Tendsto T atTop (𝓝 0)
  it : Tendsto I atTop (𝓝 i)
  slope : Tendsto D atTop (𝓝 L)

private theorem second_mono {t : ℝ} (ht : 0 ≤ t) (h : t ≤ τ) : second t 0 ≤ second τ 0 := by
  have hm : 0 ≤ 30*(τ-t) := mul_nonneg (by norm_num) (sub_nonneg.mpr h)
  have p := Real.one_le_exp_iff.mpr (show 0 ≤ 30*t by positivity)
  have r := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (30*(τ-t))) (Real.exp_pos (30*t)).le
  rw [← Real.exp_add, show 30*t+30*(τ-t) = 30*τ by ring] at r
  simp only [second,amp,sub_zero]
  linarith only [r,le_mul_of_one_le_left hm p]

namespace Segment
variable (b : Segment T G a d h X Y Z W w₀)
variable (log : LogData T G X I D w₀ i L)
include b log

theorem compare_log (cap : T w₀ ≤ τ) (short : τ ≤ 1/25) (hw : w₀ ≤ w) :
    |D w-D w₀ + I w*X w₀| ≤
      6/(hmin τ)^2*(coeff τ*size (X w₀) (Y w₀) (Z w₀)*second (T w₀) (T w)) := by
  let K := 6/(hmin τ)^2
  let M := coeff τ*size (X w₀) (Y w₀) (Z w₀)
  refine envelope (f := fun v => D v-D w₀ + I v*X w₀)
    (g := fun v => K*(M*second (T w₀) (T v)))
    (by simp [log.initial]) (by simp [second,amp]) ?_ hw
  intro v hv
  refine ⟨_,_,((log.dd v hv).sub_const (D w₀)).fun_add ((log.di v hv).mul_const (X w₀)),
    ((b.second_deriv hv).const_mul M).const_mul K, ?_⟩
  have hg := b.warp_change cap short hv
  have ht := b.tg v hv
  have hl := hpos short
  have hh := b.least_H cap hv
  have hp := hl.trans_le hh
  have hn : 0 ≤ 6*T v/H (T v) (G v)^2 := by positivity
  rw [show -(6*T v/H (T v) (G v)^2)*X v + 6*T v/H (T v) (G v)^2*X w₀ =
      -(6*T v/H (T v) (G v)^2)*(X v-X w₀) by ring,abs_mul,abs_neg,abs_of_nonneg hn]
  have hk : 6*T v/H (T v) (G v)^2 ≤ K*T v := by
    unfold K
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le hh 2)
  apply (mul_le_mul hk hg (abs_nonneg _) (hn.trans hk)).trans
  unfold M
  exact le_of_eq (by ring)

theorem log_error (cap : T w₀ ≤ τ) (short : τ ≤ 1/25) :
    |L-(D w₀ - i*X w₀)| ≤ residual τ (size (X w₀) (Y w₀) (Z w₀)) := by
  have ht := b.tg w₀ le_rfl
  have hh := hpos short
  have ht' := ht.trans_le cap
  have hc : 0 ≤ coeff τ := by unfold coeff; positivity
  have hn : 0 ≤ size (X w₀) (Y w₀) (Z w₀) := le_max_of_le_left (abs_nonneg _)
  have ss : Tendsto (fun v => second (T w₀) (T v)) atTop (𝓝 (second (T w₀) 0)) := by
    have c : Continuous (second (T w₀)) := by unfold second amp; fun_prop
    exact (c.tendsto 0).comp log.qt
  have cf := ((log.slope.sub (tendsto_const_nhds (x := D w₀))).add
    (log.it.mul (tendsto_const_nhds (x := X w₀)))).abs
  have cg := ss.const_mul (coeff τ*size (X w₀) (Y w₀) (Z w₀))
  have cr := cg.const_mul (6/(hmin τ)^2)
  rw [show L-(D w₀-i*X w₀) = L-D w₀+i*X w₀ by ring]
  apply le_trans (le_of_tendsto_of_tendsto cf cr ?_)
  · unfold residual
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (second_mono ht.le cap) (mul_nonneg hc hn)) (by positivity)
  · filter_upwards [eventually_ge_atTop w₀] with v hv
    exact b.compare_log log cap short hv

omit log in
private theorem cut_deriv {c : ℝ} (hc : 1+c*T w ≠ 0) (hw : w₀ ≤ w) :
    HasDerivAt (fun s => bound c (T s)) (-(6*T w/(1+c*T w)^2)) w := by
  have dt := b.dt w hw
  refine ((dt.const_mul 6).fun_div ((dt.const_mul c).const_add 1) hc).congr_deriv ?_
  ring

private theorem compare_cut {c σ : ℝ}
    (ok : ∀ v ≥ w₀, 0 < 1+c*T v ∧
      0 ≤ σ*(6*T v/H (T v) (G v)^2 - 6*T v/(1+c*T v)^2)) :
    σ*bound c (T w₀) ≤ σ*i := by
  let F := fun v => σ*(I v + bound c (T v))
  have df (v : ℝ) (hv : w₀ ≤ v) : ∃ q, HasDerivAt F q v ∧ 0 ≤ q := by
    obtain ⟨h₁,h₂⟩ := ok v hv
    refine ⟨_,((log.di v hv).fun_add (b.cut_deriv h₁.ne' hv)).const_mul σ, ?_⟩
    simpa only [sub_eq_add_neg] using h₂
  have cont : ContinuousOn F (Ici w₀) := by
    intro v hv
    obtain ⟨_,d₀,_⟩ := df v hv
    exact d₀.continuousAt.continuousWithinAt
  have bt : Tendsto (fun v => bound c (T v)) atTop (𝓝 (0:ℝ)) := by
    have p := (log.qt.const_mul 6).div ((log.qt.const_mul c).const_add 1) (by norm_num)
    simp at p
    exact p
  have ft : Tendsto F atTop (𝓝 (σ*i)) := by
    simpa only [F,add_zero] using (log.it.add bt).const_mul σ
  have zero : F w₀ = σ*bound c (T w₀) := by simp [F,log.initial]
  rw [← zero]
  refine ge_of_tendsto ft ?_
  filter_upwards [eventually_ge_atTop w₀] with v hv
  exact increase hv cont (fun _ hu => df _ hu.1.le)

theorem coefficients : bound 4 (T w₀) ≤ i ∧ i ≤ bound (-8) (T w₀) := by
  constructor
  · have cmp := b.compare_cut log (c := 4) (σ := 1) (by
      intro v hv
      have ht := b.tg v hv
      have hh := (b.box_at hv).lower
      refine ⟨by positivity, ?_⟩
      rw [one_mul,sub_nonneg]
      have hp : 0 < H (T v) (G v) := by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hp.le (b.h_bounds hv).2 2))
    simpa using cmp
  · have cmp := b.compare_cut log (c := -8) (σ := -1) (by
      intro v hv
      have ht := b.tg v hv
      have hp : 0 < 1+ -8*T v := by linarith only [(b.box_at hv).short]
      refine ⟨hp, ?_⟩
      rw [neg_one_mul,neg_sub,sub_nonneg]
      have up : 1+ -8*T v ≤ H (T v) (G v) := by
        simpa only [hmin,neg_mul,sub_eq_add_neg] using (b.h_bounds hv).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hp.le up 2))
    linarith only [cmp]

theorem slope_test (cap : T w₀ ≤ τ) (short : τ ≤ 1/25)
    (test : ∀ j, bound 4 (T w₀) ≤ j → j ≤ bound (-8) (T w₀) →
      residual τ (size (X w₀) (Y w₀) (Z w₀)) < |D w₀ - j*X w₀|) : L ≠ 0 := by
  intro vanish
  have p := b.log_error log cap short
  rw [vanish,zero_sub,abs_neg] at p
  exact (test i (b.coefficients log).1 (b.coefficients log).2).not_ge p

end Segment

#print axioms Segment.compare_log
#print axioms Segment.log_error
#print axioms Segment.coefficients
#print axioms Segment.slope_test
end PC3461.Projection.Zero.Strip
