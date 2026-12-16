import ZeroConeGrowth

/- Forward bounds for the matched solution with w = −log Q.
An integrating factor gives the constant barrier V < (14/5) U. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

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
structure Return (G A b U V : ℝ → ℝ) (w₀ : ℝ) : Prop where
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
  g₀ : 3/5 ≤ G w₀
  b₀ : 13/5 ≤ b w₀
  a₀ : 0 < A w₀ ∧ A w₀ ≤ 6/25
  u₀ : 0 < U w₀ ∧ U w₀ ≤ 3/25

namespace Return
variable {G A b U V : ℝ → ℝ} (h : Return G A b U V w₀) (hw : w₀ ≤ w)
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

theorem g_lower : 3/5 ≤ G w := by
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

theorem b_lower : 13/5 ≤ b w := by
  have m : Growing w₀ 0 b := by
    intro a ha
    refine ⟨_, h.db a ha, ?_⟩
    rw [zero_mul, zero_add]
    exact (div_pos (h.acceleration ha) (h.down a ha)).le
  exact h.b₀.trans (by simpa using m.mon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw)

theorem barrier : V w < (14/5)*U w := by
  let f := fun a => V a - (14/5)*U a
  have m : Growing w₀ (-2/5) f := by
    intro a ha
    refine ⟨_, (h.dv a ha).fun_sub ((h.du a ha).const_mul (14/5)), ?_⟩
    have hb := h.down a ha
    have bl := h.b_lower ha
    have c₁ : 0 ≤ 11/10 - (14/5)*G a / b a :=
      sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith only [bl,(h.warp a ha).2]))
    have c₂ : 0 ≤ 98/25 - 10 / b a :=
      sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith only [bl]))
    dsimp only [f]
    convert add_nonneg (mul_nonneg c₁ (h.mode a ha).le) (mul_nonneg c₂ (h.u_pos ha).le) using 1
    ring
  have last : ∀ᶠ a in atTop, f a < 0 := by
    filter_upwards [h.ratio.eventually_lt_const (show (0:ℝ)<14/5 by norm_num),
      eventually_ge_atTop w₀] with a hr ha
    exact sub_neg.mpr ((div_lt_iff₀ (h.u_pos ha)).mp hr)
  exact sub_neg.mp (m.neg last hw)

theorem comparison : (14/5)*G w < b w := by
  rcases le_total (14/5) (b w) with h₁|h₁
  · linarith only [h₁,(h.warp w hw).2]
  have pr := mul_nonneg (sub_nonneg.mpr (h.b_lower hw)) (sub_nonneg.mpr h₁)
  linarith only [pr, h.acceleration hw, h.b_lower hw, h₁]

theorem u_upper : U w ≤ 3/25 := by
  have m : Growing w₀ 0 (fun z => 3/25 - U z) := by
    intro a ha
    refine ⟨_, (h.du a ha).const_sub (3/25), ?_⟩
    have q : G a * V a / b a < U a := by
      apply (div_lt_iff₀ (h.down a ha)).mpr
      have p := mul_lt_mul_of_pos_left (h.barrier ha) (h.warp a ha).1
      have r := mul_lt_mul_of_pos_right (h.comparison ha) (h.u_pos ha)
      linarith only [p,r]
    linarith only [q]
  exact sub_nonneg.mp (m.nonneg (sub_nonneg.mpr h.u₀.2) hw)

theorem a_upper : A w ≤ 6/25 := by
  have m : Growing w₀ (1/2) (fun z => 6/25 - A z) := by
    intro a ha
    refine ⟨_, (h.da a ha).const_sub (6/25), ?_⟩
    have q : U a / b a ≤ 3/25 := by
      apply (div_le_iff₀ (h.down a ha)).mpr
      linarith only [h.u_upper ha, h.b_lower ha]
    linarith only [q]
  exact sub_nonneg.mp (m.nonneg (sub_nonneg.mpr h.a₀.2) hw)

theorem v_upper : V w ≤ 9/25 := by
  linarith only [h.barrier hw, h.u_upper hw]

theorem t_upper : 1 / b w ≤ 5/13 := by
  apply (div_le_iff₀ (h.down w hw)).mpr
  linarith only [h.b_lower hw]

end Return

#print axioms Return.acceleration
#print axioms Return.barrier
#print axioms Return.u_upper
#print axioms Return.a_upper
#print axioms Return.v_upper
#print axioms Return.t_upper
end PC3461.Projection.Zero.Cone
