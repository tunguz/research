import ZeroConeGrowth
import ZeroFaceBoxes
import Mathlib.Analysis.Calculus.Deriv.Slope

/- Forward bounds for the matched solution with w = −log Q.
The first five equations are as in ZeroConeForward. Two constant
barriers suffice on the larger boxes for the six-coordinate test. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

variable {w₀ w k : ℝ} {f : ℝ → ℝ}

private def Growing (w₀ k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a ≥ w₀, ∃ p, HasDerivAt f p a ∧ 0 ≤ k*f a + p

private theorem Growing.mon (h : Growing w₀ k f) :
    MonotoneOn (fun a => Real.exp (k*a) * f a) (Ici w₀) := by
  have hd (a : ℝ) (ha : w₀ ≤ a) :
      ∃ d, HasDerivAt (fun y => Real.exp (k*y) * f y) d a ∧ 0 ≤ d := by
    obtain ⟨p, hp, hp'⟩ := h a ha
    refine ⟨_, (((hasDerivAt_id' a).const_mul k).exp).fun_mul hp, ?_⟩
    convert mul_nonneg (Real.exp_pos (k*a)).le hp' using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici w₀) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,h',_⟩ := hd a ha
    exact h'.continuousAt.continuousWithinAt
  · intro a ha
    obtain ⟨_,h',_⟩ := hd a (interior_subset ha)
    exact h'.differentiableAt.differentiableWithinAt
  · intro a ha
    obtain ⟨_,h',h''⟩ := hd a (interior_subset ha)
    rwa [h'.deriv]

private theorem Growing.pos (h : Growing w₀ k f) (init : 0 < f w₀)
    (hw : w₀ ≤ w) : 0 < f w :=
  pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) init)
    (h.mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw)) (Real.exp_pos _).le

private theorem Growing.nonneg (h : Growing w₀ k f) (init : 0 ≤ f w₀)
    (hw : w₀ ≤ w) : 0 ≤ f w :=
  nonneg_of_mul_nonneg_right (le_trans (mul_nonneg (Real.exp_pos _).le init)
    (h.mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw)) (Real.exp_pos _)

private theorem Growing.neg (h : Growing w₀ k f) (last : ∀ᶠ a in atTop, f a < 0)
    (hw : w₀ ≤ w) : f w < 0 := by
  obtain ⟨a,ha,h'⟩ := ((eventually_ge_atTop w).and last).exists
  have l := h.mon (mem_Ici.mpr hw) (mem_Ici.mpr (hw.trans ha)) ha
  exact neg_of_mul_neg_right (l.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) h'))
    (Real.exp_pos _).le

/-- Five background equations on the terminal ray and the two endpoint limits.
The hypotheses include b > 0, as required to use w as coordinate. -/
structure Return (B : Band) (G A b U V : ℝ → ℝ) (w₀ : ℝ) : Prop where
  dg : ∀ w ≥ w₀, HasDerivAt G (A w / b w) w
  da : ∀ w ≥ w₀, HasDerivAt A (-(A w)/2 + U w / b w) w
  db : ∀ w ≥ w₀, HasDerivAt b (((b w)^2/2 + 2 - 6*G w) / b w) w
  du : ∀ w ≥ w₀, HasDerivAt U (-(U w) + G w*V w/b w) w
  dv : ∀ w ≥ w₀, HasDerivAt V (-10*U w/b w + 3*V w/2) w
  warp : ∀ w ≥ w₀, 0 < G w ∧ G w < 1
  down : ∀ w ≥ w₀, 0 < b w
  mode : ∀ w ≥ w₀, 0 < V w
  axis : Tendsto b atTop atTop
  ratio : Tendsto (fun w => V w / U w) atTop (𝓝 0)
  g₀ : B.gmin ≤ G w₀
  b₀ : B.bmin ≤ b w₀
  a₀ : 0 < A w₀ ∧ A w₀ ≤ B.amax
  u₀ : 0 < U w₀ ∧ U w₀ ≤ B.umax

namespace Return
variable {B : Band} {G A b U V : ℝ → ℝ} (h : Return B G A b U V w₀) (hw : w₀ ≤ w)
include h hw

theorem u_pos : 0 < U w := by
  have m : Growing w₀ 1 U := by
    intro a ha
    refine ⟨_, h.du a ha, ?_⟩
    have p := div_pos (mul_pos (h.warp a ha).1 (h.mode a ha)) (h.down a ha)
    linarith only [p]
  exact m.pos h.u₀.1 hw

theorem a_pos : 0 < A w := by
  have m : Growing w₀ (1/2) A := by
    intro a ha
    refine ⟨_, h.da a ha, ?_⟩
    have p := div_pos (h.u_pos ha) (h.down a ha)
    linarith only [p]
  exact m.pos h.a₀.1 hw

theorem g_lower : B.gmin ≤ G w := by
  have m : Growing w₀ 0 G := by
    intro a ha
    refine ⟨_, h.dg a ha, ?_⟩
    rw [zero_mul, zero_add]
    exact (div_pos (h.a_pos ha) (h.down a ha)).le
  exact h.g₀.trans (by simpa using m.mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw)

theorem acceleration : 0 < (b w)^2/2 + 2 - 6*G w := by
  let f := fun a => 6*G a - b a * b a / 2 - 2
  have m : Growing w₀ (-1) f := by
    intro a ha
    have db := h.db a ha
    have hba := h.down a ha
    refine ⟨_, (((h.dg a ha).const_mul 6).fun_sub ((db.fun_mul db).div_const 2)).sub_const 2, ?_⟩
    dsimp only [f]
    convert (div_pos (mul_pos (show (0:ℝ) < 6 by norm_num) (h.a_pos ha)) hba).le using 1
    field_simp
    ring
  have last : ∀ᶠ a in atTop, f a < 0 := by
    filter_upwards [h.axis.eventually (eventually_ge_atTop 4), eventually_ge_atTop w₀] with a hb ha
    dsimp only [f]
    nlinarith only [(h.warp a ha).2, hb]
  have s := m.neg last hw
  dsimp only [f] at s
  linarith only [s]

omit hw in
theorem b_mon : MonotoneOn b (Ici w₀) := by
  have m : Growing w₀ 0 b := by
    intro a ha
    refine ⟨_, h.db a ha, ?_⟩
    rw [zero_mul, zero_add]
    exact (div_pos (h.acceleration ha) (h.down a ha)).le
  simpa using m.mon

theorem b_lower : B.bmin ≤ b w :=
  h.b₀.trans (h.b_mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw)

theorem b_min : 9/4 ≤ b w :=
  le_trans (by cases B <;> norm_num [Band.bmin]) (h.b_lower hw)

theorem warp_upper : 12*G w ≤ (b w)^2+4 := by linarith only [h.acceleration hw]

omit h hw in
private theorem threshold {f : ℝ → ℝ} {w : ℝ}
    (test : ∀ a ≥ w, ∃ d, HasDerivAt f d a ∧ (0 ≤ f a → 0 < d))
    (last : ∀ᶠ a in atTop, f a < 0) : f w < 0 := by
  by_contra! hw'
  obtain ⟨v,hv,he⟩ := ((eventually_ge_atTop w).and last).exists
  have hc : ContinuousOn f (Icc w v) := by
    intro a ha
    obtain ⟨_,d,_⟩ := test a ha.1
    exact d.continuousAt.continuousWithinAt
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hc
  have hn := hw'.trans (hm (left_mem_Icc.mpr hv))
  have hl : a < v := lt_of_le_of_ne ha.2 (fun eq => he.not_ge (eq ▸ hn))
  obtain ⟨d,hd,dp⟩ := test a ha.1
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually_const_lt (dp hn)
  obtain ⟨c,hc',hc''⟩ := (hs.and (Ioo_mem_nhdsGT hl : ∀ᶠ c in 𝓝[>] a, c ∈ Ioo a v)).exists
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hc''.1), zero_mul, sub_pos] at hc'
  exact hc'.not_ge (hm (show c ∈ Icc w v from ⟨ha.1.trans hc''.1.le,hc''.2.le⟩))

private theorem barrier_at {j : ℝ} (hj : 0 < j)
    (hj' : ∀ a ≥ w, j*G a < 3*b a/2 ∧ 10+j^2*G a < 5*j*b a/2) :
    V w < j*U w := by
  apply sub_neg.mp
  apply threshold (f := fun a => V a - j*U a)
  · intro a ha
    have ha' := hw.trans ha
    refine ⟨_, (h.dv a ha').fun_sub ((h.du a ha').const_mul j), ?_⟩
    intro hp
    obtain ⟨i,k⟩ := hj' a ha
    apply pos_of_mul_pos_right _ (h.down a ha').le
    convert add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_pos.mpr i).le hp)
      (mul_pos (sub_pos.mpr k) (h.u_pos ha')) using 1
    have hb := h.down a ha'
    field_simp
    ring
  · filter_upwards [h.ratio.eventually_lt_const hj, eventually_ge_atTop w₀] with a hr ha
    exact sub_neg.mpr ((div_lt_iff₀ (h.u_pos ha)).mp hr)

theorem early_barrier : V w < (59/20)*U w := by
  apply h.barrier_at hw (by norm_num)
  intro a ha
  have ha' := hw.trans ha
  have hb := h.b_min ha'
  constructor
  · linarith only [hb,(h.warp a ha').2]
  rcases le_total 3 (b a) with bs|bs
  · linarith only [bs,(h.warp a ha').2]
  have pr := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bs)
  linarith only [hb,pr,h.warp_upper ha']

theorem late_barrier (b₀ : 23/10 ≤ b w) : V w < (14/5)*U w := by
  apply h.barrier_at hw (by norm_num)
  intro a ha
  have ha' := hw.trans ha
  have hb := b₀.trans (h.b_mon (mem_Ici.mpr hw) (mem_Ici.mpr ha') ha)
  constructor
  · linarith only [hb,(h.warp a ha').2]
  rcases le_total 3 (b a) with bs|bs
  · linarith only [bs,(h.warp a ha').2]
  have pr := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bs)
  linarith only [hb,pr,h.warp_upper ha']

theorem comparison : G w * V w < b w * U w := by
  have hb := h.b_min hw
  have hg := h.warp_upper hw
  rcases le_total (b w) (23/10) with bs|bs
  · have q : G w * (59/20) < b w := by
      have pr := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bs)
      linarith only [pr,hg,bs,hb]
    exact (mul_lt_mul_of_pos_left (h.early_barrier hw) (h.warp w hw).1).trans
      (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right q (h.u_pos hw))
  · have q : G w * (14/5) < b w := by
      rcases le_total (14/5) (b w) with t|t
      · linarith only [(h.warp w hw).2,t]
      have pr := mul_nonneg (sub_nonneg.mpr bs) (sub_nonneg.mpr t)
      linarith only [pr,hg,bs,t]
    exact (mul_lt_mul_of_pos_left (h.late_barrier hw bs) (h.warp w hw).1).trans
      (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right q (h.u_pos hw))

theorem u_upper : U w ≤ B.umax := by
  have m : Growing w₀ 0 (fun z => B.umax - U z) := by
    intro a ha
    refine ⟨_, (h.du a ha).const_sub B.umax, ?_⟩
    have q : G a * V a / b a < U a := by
      apply (div_lt_iff₀ (h.down a ha)).mpr
      rw [mul_comm (U a)]
      exact h.comparison ha
    linarith only [q]
  exact sub_nonneg.mp (m.nonneg (sub_nonneg.mpr h.u₀.2) hw)

theorem a_upper : A w ≤ B.amax := by
  have m : Growing w₀ (1/2) (fun z => B.amax - A z) := by
    intro a ha
    refine ⟨_, (h.da a ha).const_sub B.amax, ?_⟩
    have q : U a / b a ≤ B.amax/2 := by
      apply (div_le_iff₀ (h.down a ha)).mpr
      apply le_trans (h.u_upper ha)
      have hb := h.b_min ha
      cases B <;> simp only [Band.umax,Band.amax] <;> linarith only [hb]
    linarith only [q]
  exact sub_nonneg.mp (m.nonneg (sub_nonneg.mpr h.a₀.2) hw)

theorem v_upper : V w ≤ 3*B.umax := by
  linarith only [h.early_barrier hw, h.u_upper hw, h.u_pos hw]

theorem box : Box B (G w) (A w) (b w) (U w) (V w) :=
  ⟨⟨h.g_lower hw,(h.warp w hw).2.le⟩,⟨(h.a_pos hw).le,h.a_upper hw⟩,h.b_lower hw,
    ⟨(h.u_pos hw).le,h.u_upper hw⟩,⟨(h.mode w hw).le,h.v_upper hw⟩,h.warp_upper hw⟩

end Return
#print axioms Return.early_barrier
#print axioms Return.late_barrier
#print axioms Return.comparison
#print axioms Return.box
end PC3461.Projection.Zero.Face
