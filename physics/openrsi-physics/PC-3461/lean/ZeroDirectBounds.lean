import ZeroDirectJacobian

/- Propagate the cap bounds using strict first and last contacts and
fourth-power comparison functions, avoiding numerical exponentials. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Direct

variable {w₀ w M : ℝ} {f : ℝ → ℝ}

private theorem first_contact (hf : ContinuousOn f (Ici w₀)) (init : f w₀ < M)
    (bar : ∀ w > w₀, M ≤ f w → ∃ p, HasDerivAt f p w ∧ p < 0)
    (hw : w₀ ≤ w) : f w < M := by
  by_contra! bad
  let S := {a | a ∈ Ici w₀ ∧ M ≤ f a}
  have sc : IsClosed S := isClosed_Ici.isClosed_le continuousOn_const hf
  have low := sc.isLeast_csInf ⟨w,hw,bad⟩ ⟨w₀,fun _ ha => ha.1⟩
  let u := sInf S
  have hu : M ≤ f u := low.1.2
  have gt : w₀ < u := lt_of_le_of_ne low.1.1 (by
    intro e
    rw [← e] at hu
    exact not_lt.mpr hu init)
  obtain ⟨p,hp,hp'⟩ := bar u gt hu
  have hs := (hp.tendsto_slope.mono_left (nhdsLT_le_nhdsNE u)).eventually_lt_const hp'
  have hl : ∀ᶠ a in 𝓝[<] u, w₀ < a := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds gt)
  have hh : ∀ᶠ a in 𝓝[<] u, a < u := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',has⟩ := (hl.and (hh.and hs)).exists
  rw [slope_def_field] at has
  rw [div_lt_iff_of_neg (sub_neg.mpr ha'), zero_mul] at has
  have hfa : f u < f a := sub_pos.mp has
  exact (not_le.mpr ha') (low.2 ⟨ha.le,hu.trans hfa.le⟩)

private theorem last_contact (hf : ContinuousOn f (Ici w₀))
    (last : ∀ᶠ a in atTop, f a < M)
    (bar : ∀ w ≥ w₀, f w = M → ∃ p, HasDerivAt f p w ∧ 0 < p)
    (hw : w₀ ≤ w) : f w < M := by
  by_contra! bad
  let S := {a | a ∈ Ici w₀ ∧ M ≤ f a}
  have sc : IsClosed S := isClosed_Ici.isClosed_le continuousOn_const hf
  obtain ⟨top,ht⟩ := eventually_atTop.1 last
  have bnd : BddAbove S := by
    refine ⟨top,fun a ha => ?_⟩
    exact (not_le.mp (fun h => not_lt.mpr ha.2 (ht a h))).le
  have high := sc.isGreatest_csSup ⟨w,hw,bad⟩ bnd
  let u := sSup S
  have hu : M ≤ f u := high.1.2
  have hw₀ : w₀ ≤ u := high.1.1
  have hh : ∀ᶠ a in 𝓝[>] u, u < a := self_mem_nhdsWithin
  have eq : f u = M := by
    apply le_antisymm _ hu
    by_contra! gt
    have gt' := (hf u (mem_Ici.mpr hw₀)).tendsto.eventually_const_lt gt
    obtain ⟨a,ha,fa⟩ := (hh.and (gt'.filter_mono (nhdsWithin_mono u
      (Ioi_subset_Ici_iff.mpr hw₀)))).exists
    exact (not_le.mpr ha) (high.2 ⟨(hw₀.trans ha.le),fa.le⟩)
  obtain ⟨p,hp,hp'⟩ := bar u hw₀ eq
  have hs := (hp.tendsto_slope.mono_left (nhdsGT_le_nhdsNE u)).eventually_const_lt hp'
  obtain ⟨a,ha,has⟩ := (hh.and hs).exists
  rw [slope_def_field] at has
  rw [lt_div_iff₀ (sub_pos.mpr ha),zero_mul] at has
  have hfa : f u < f a := sub_pos.mp has
  exact (not_le.mpr ha) (high.2 ⟨hw₀.trans ha.le,hu.trans hfa.le⟩)

variable {T G a d h : ℝ → ℝ}

structure Background (T G a d h : ℝ → ℝ) (w₀ : ℝ) : Prop where
  dt : ∀ w ≥ w₀, HasDerivAt T (-T w) w
  da : ∀ w ≥ w₀, HasDerivAt a (fa (T w) (G w) (a w) (d w)) w
  dd : ∀ w ≥ w₀, HasDerivAt d (fd (T w) (G w) (d w) (h w)) w
  dh : ∀ w ≥ w₀, HasDerivAt h (fh (T w) (G w) (h w)) w
  tg : ∀ w ≥ w₀, 0 < T w
  warp : ∀ w ≥ w₀, 0 < G w ∧ G w < 1
  initial : T w₀ ≤ 1/16 ∧ |a w₀| < 2 ∧ |d w₀| < 3
  axis : Tendsto h atTop (𝓝 (-10/3))

namespace Background
variable (b : Background T G a d h w₀)
include b

theorem decreasing : StrictAntiOn T (Ici w₀) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · exact fun w hw => (b.dt w hw).continuousAt.continuousWithinAt
  · intro w hw
    have k := interior_subset hw
    rw [(b.dt w k).deriv]
    exact neg_lt_zero.mpr (b.tg w k)

theorem upper_time (hw : w₀ ≤ w) : T w ≤ 1/16 :=
  (b.decreasing.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw).trans b.initial.1

theorem strict_H (hw : w₀ ≤ w) : 1/2 < H (T w) (G w) := by
  unfold H C
  linarith only [b.upper_time hw, mul_lt_mul_of_pos_left (b.warp w hw).2 (b.tg w hw)]

theorem ratio (hw : w₀ ≤ w) : -4 ≤ h w ∧ h w ≤ -3 := by
  have hc : ContinuousOn h (Ici w₀) := fun a ha => (b.dh a ha).continuousAt.continuousWithinAt
  constructor
  · have low : -h w < 4 := by
      refine last_contact (f := fun x => -h x) hc.neg ?_ ?_ hw
      · filter_upwards [b.axis.eventually_const_lt (show (-4:ℝ) < -10/3 by norm_num)] with a ha
        linarith only [ha]
      intro a ha he
      refine ⟨_, (b.dh a ha).fun_neg, neg_pos.mpr ?_⟩
      have hp : 0 < H (T a) (G a) := by linarith only [b.strict_H ha]
      apply div_neg_of_neg_of_pos _ hp
      rw [show h a = -4 by linarith only [he]]
      unfold C
      linarith only [b.upper_time ha, mul_lt_mul_of_pos_left (b.warp a ha).2 (b.tg a ha)]
    linarith only [low]
  · apply le_of_lt
    refine last_contact hc (b.axis.eventually_lt_const (by norm_num)) ?_ hw
    intro a ha he
    refine ⟨_, b.dh a ha, ?_⟩
    have hp : 0 < H (T a) (G a) := by linarith only [b.strict_H ha]
    apply div_pos _ hp
    rw [he]
    unfold C
    linarith only [b.upper_time ha,mul_pos (b.tg a ha) (b.warp a ha).1]


private theorem weighted {F : ℝ → ℝ} {B : ℝ} (hB : 0 < B) (hs : B < 16)
    (hm : 0 < M) (base : F w₀ < M)
    (ODE : ∀ v ≥ w₀, ∃ p, HasDerivAt F p v ∧ (M ≤ F v → p ≤ 4*B*T v*F v))
    (hw : w₀ ≤ w) : F w * (1-B/16)^4 < M := by
  let P := fun v => 1-B/16+B*T v
  let R := fun v => F v * (P v)^4
  have limits (v : ℝ) (hv : w₀ ≤ v) : 1-B/16 ≤ P v ∧ P v ≤ 1 := by
    dsimp only [P]
    constructor <;> linarith only [mul_pos hB (b.tg v hv),
      mul_le_mul_of_nonneg_left (b.upper_time hv) hB.le]
  have pos : 0 < 1-B/16 := by linarith
  have cont : ContinuousOn R (Ici w₀) := by
    intro v hv
    obtain ⟨p,df,_⟩ := ODE v hv
    exact (df.fun_mul ((((b.dt v hv).const_mul B).const_add (1-B/16)).pow 4)).continuousAt.continuousWithinAt
  have init : R w₀ < M := by
    have lim := limits w₀ le_rfl
    have p : 0 < P w₀ := pos.trans_le lim.1
    have q := pow_le_one₀ p.le lim.2 (n := 4)
    exact (mul_lt_mul_of_pos_right base (pow_pos p 4)).trans_le
      (mul_le_of_le_one_right hm.le q)
  have final : R w < M := by
    refine first_contact cont init ?_ hw
    intro v hv hmv
    have lim := limits v hv.le
    have t := b.tg v hv.le
    have hp : 0 < P v := pos.trans_le lim.1
    have lo : P v < 1 := by
      have a := b.decreasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv.le) hv
      dsimp only [P]
      linarith only [mul_lt_mul_of_pos_left (a.trans_le b.initial.1) hB]
    have m : M ≤ F v := by
      have fp := pos_of_mul_pos_left (show 0 < F v * P v ^ 4 from hm.trans_le hmv)
        (pow_nonneg hp.le 4)
      exact hmv.trans (mul_le_of_le_one_right fp.le (pow_le_one₀ hp.le lo.le))
    obtain ⟨p,df,lip⟩ := ODE v hv.le
    have dp := ((b.dt v hv.le).const_mul B).const_add (1-B/16)
    refine ⟨_,df.fun_mul (dp.pow 4),?_⟩
    have fp := hm.trans_le m
    have strict := mul_lt_mul_of_pos_left lo
      (show 0 < 4*B*T v*F v by positivity)
    have prod := mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_right (lip m) hp.le).trans_lt strict) (pow_pos hp 3)
    dsimp only [P] at prod
    norm_num [P]
    linarith only [prod]
  rcases le_or_gt (F w) 0 with neg|pf
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg neg (by positivity)) hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pos.le (limits w hw).1 4) pf.le) final

theorem curvature (hw : w₀ ≤ w) : |d w| ≤ 6 := by
  have side (m : ℝ) (hm : |m| ≤ 1) : m*d w < 6 := by
    have start : m*d w₀ < 3 :=
      (le_abs_self _).trans_lt (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans_lt b.initial.2.2)
    have est : m*d w * (1-(5/2)/16)^4 < 3 := by
      refine b.weighted (F := fun x => m*d x) (B := 5/2) (M := 3) (by norm_num)
        (by norm_num) (by norm_num) start ?_ hw
      intro v hv
      refine ⟨_, (b.dd v hv).const_mul m, ?_⟩
      intro ge
      have H₀ := b.strict_H hv
      have h₀ : 0 < H (T v) (G v) := by linarith
      have hd : 0 ≤ m*d v := by linarith only [ge]
      have n := b.ratio hv
      have ll : -(L (G v) (h v)) ≤ 5 := by
        unfold L C
        linarith only [(b.warp v hv).1, mul_le_mul_of_nonneg_left n.1 (b.warp v hv).1.le]
      have eq : m*fd (T v) (G v) (d v) (h v) =
          (-L (G v) (h v) / H (T v) (G v)) * (T v * (m*d v)) := by unfold fd; ring
      rw [eq]
      have bound : -L (G v) (h v) / H (T v) (G v) ≤ 10 :=
        (div_le_iff₀ h₀).mpr (by linarith only [ll,H₀])
      linarith only [mul_le_mul_of_nonneg_right bound (mul_nonneg (b.tg v hv).le hd)]
    linarith only [est]
  exact abs_le.mpr ⟨by linarith only [side (-1) (by norm_num)],
    by linarith only [side 1 (by norm_num)]⟩

theorem slope (hw : w₀ ≤ w) : |a w| ≤ 9/2 := by
  have side (m : ℝ) (hm : |m| ≤ 1) : m*a w < 9/2 := by
    have base : m*a w₀ < 2 :=
      (le_abs_self _).trans_lt (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans_lt b.initial.2.1)
    have est : (m*a w + 3/2) * (1-2/16)^4 < 7/2 := by
      refine b.weighted (F := fun x => m*a x + 3/2) (B := 2) (M := 7/2) (by norm_num)
        (by norm_num) (by norm_num) (by linarith only [base]) ?_ hw
      intro v hv
      refine ⟨_, ((b.da v hv).const_mul m).add_const (3/2), ?_⟩
      intro ge
      have H₀ := b.strict_H hv
      have h₀ : 0 < H (T v) (G v) := by linarith
      have ma : 0 ≤ m*a v := by linarith only [ge]
      have ll : -C (G v) ≤ 4 := by unfold C; linarith only [(b.warp v hv).1]
      have ld : -(m*d v) ≤ 6 := by
        apply (neg_le_abs _).trans
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (b.curvature hv)
      have num : -C (G v)*(m*a v) - m*d v ≤ 4*(m*a v + 3/2) := by
        linarith only [mul_le_mul_of_nonneg_right ll ma,ld]
      have eq : m*fa (T v) (G v) (a v) (d v) =
          T v * ((-C (G v)*(m*a v)-m*d v)/H (T v) (G v)) := by unfold fa; ring
      rw [eq]
      have bound : (-C (G v)*(m*a v)-m*d v)/H (T v) (G v) ≤ 8*(m*a v + 3/2) := by
        apply (div_le_iff₀ h₀).mpr
        linarith only [num,mul_le_mul_of_nonneg_left H₀.le (show 0 ≤ m*a v + 3/2 by linarith)]
      linarith only [mul_le_mul_of_nonneg_left bound (b.tg v hv).le]
    linarith only [est]
  exact abs_le.mpr ⟨by linarith only [side (-1) (by norm_num)],
    by linarith only [side 1 (by norm_num)]⟩

theorem box (hw : w₀ ≤ w) : Box (T w) (G w) (a w) (d w) (h w) :=
  ⟨⟨(b.tg w hw).le,b.upper_time hw⟩, ⟨(b.warp w hw).1.le,(b.warp w hw).2.le⟩,
    b.slope hw,b.curvature hw,b.ratio hw⟩


/-- Sufficient data on the matched segment for the direct return bound.
The interval recomputation of the initial values and their derivatives
is external to this result. -/
theorem tangent {X Y Z W : ℝ → ℝ}
    (dx : ∀ w ≥ w₀, HasDerivAt X (rx (T w) (G w) (a w) (X w) (Y w)) w)
    (dy : ∀ w ≥ w₀, HasDerivAt Y (ry (T w) (G w) (a w) (d w) (X w) (Y w) (Z w)) w)
    (dz : ∀ w ≥ w₀, HasDerivAt Z (rz (T w) (G w) (d w) (h w) (X w) (Z w) (W w)) w)
    (dw : ∀ w ≥ w₀, HasDerivAt W (rw₀ (T w) (G w) (h w) (X w) (W w)) w)
    (axis : Tendsto W atTop (𝓝 0)) :
    |W w₀| ≤ 12 * max (|X w₀|) (max (|Y w₀|/8) (|Z w₀|/20)) := by
  have r : Ray X Y Z W w₀ := by
    refine ⟨?_,axis⟩
    intro w hw
    exact ⟨T w,G w,a w,d w,h w,b.box hw,dx w hw,dy w hw,dz w hw,dw w hw⟩
  exact r.tangent

end Background
#print axioms Background.ratio
#print axioms Background.box
#print axioms Background.tangent
end PC3461.Projection.Zero.Direct
