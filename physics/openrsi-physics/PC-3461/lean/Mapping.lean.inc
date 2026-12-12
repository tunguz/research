/- The contraction acts on continuous pairs (g,w), with G = 3/14 + g/10000.
The step relation allows any continuous representative of T off the interval. -/
namespace FP
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

def nextG (g w T : ℝ → ℝ) (x : ℝ) :=
  restoreBeta (warp g) (solv g) w T x -
    restoreMean (rho (solv g) w) (restoreBeta (warp g) (solv g) w T)

def nextW (T : ℝ → ℝ) (x : ℝ) := 1 + ∫ y in (0 : ℝ)..x, T y

abbrev Auxiliary (g w T : ℝ → ℝ) := TData (solv g) (src g w (solv g)) T

def step (g w a b : ℝ → ℝ) : Prop :=
  ∃ T : ℝ → ℝ, Auxiliary g w T ∧ a = nextG g w T ∧ b = nextW T

variable {g w g' w' T T' : ℝ → ℝ}

lemma warp_smooth {n : ℕ} (cg : ContDiffOn ℝ n g I) : ContDiffOn ℝ n (warp g) I :=
  contDiffOn_const.add (cg.div contDiffOn_const (by intros; norm_num))

lemma beta_smooth {n : ℕ} (cg : ContDiffOn ℝ n g I) (cw : ContDiffOn ℝ n w I) :
    ContDiffOn ℝ (↑n+1) (restoreBeta (warp g) (solv g) w T) I := by
  have h := quadratic_smooth (g := fun y => warp g y * w y) ((warp_smooth cg).mul cw)
  exact ((contDiffOn_const.mul (contDiffOn_id.pow 2)).add h).div contDiffOn_const
    (by intros; norm_num)

lemma nextG_smooth {n : ℕ} (cg : ContDiffOn ℝ n g I) (cw : ContDiffOn ℝ n w I) :
    ContDiffOn ℝ (↑n+1) (nextG g w T) I :=
  (beta_smooth cg cw).sub contDiffOn_const

lemma nextW_smooth {n : ℕ} (ct : ContDiffOn ℝ n T I) :
    ContDiffOn ℝ (↑n+1) (nextW T) I :=
  contDiffOn_const.add (primitive_smooth ct)

namespace Box
variable (h : Box g w)
include h

lemma control : Control g w (solv g) := by
  refine ⟨h, solv_cont h.cg, ?_⟩
  intro x hx
  have hh := abs_le.mp (solv_bounds h.cg h.gb x hx).1
  have hn := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  constructor <;> linarith

lemma slopes : 0 < derivWithin (solv g) I (-1) ∧ derivWithin (solv g) I 1 < 0 := by
  have hl := abs_le.mp (solv_bounds h.cg h.gb (-1) (by norm_num)).2
  have hr := abs_le.mp (solv_bounds h.cg h.gb 1 (by norm_num)).2
  constructor <;> linarith

lemma center : |solv g 0| ≤ 0.36 ∧ |deriv (solv g) 0| ≤ 0.0006 := by
  have hc := solv_bounds h.cg h.gb 0 (by norm_num)
  rw [solv_deriv_eq h.cg 0 (by norm_num)]
  exact ⟨by rw [abs_le]; constructor <;> linarith [abs_le.mp hc.1], by simpa using hc.2⟩

lemma exists_aux : ∃ T, Auxiliary g w T := by
  have c := h.control
  obtain ⟨t, ct, ht⟩ := regT (n := 0) (f := src g w (solv g)) (Q := solv g)
    (by simpa using c.srcCont)
    (by simpa using solv_smooth (n := 0) (g := g) (by simpa using h.cg))
    (solv_left g) (solv_right g) h.slopes.1 h.slopes.2 c.qpos c.srcZero
  exact ⟨t, c.cq, c.srcCont, ct.continuousOn, ht, c.srcZero, c.qb, c.srcBound⟩

lemma smooth_aux {n : ℕ} (a : Auxiliary g w T)
    (cg : ContDiffOn ℝ n g I) (cw : ContDiffOn ℝ n w I) : ContDiffOn ℝ n T I := by
  have cf : ContDiffOn ℝ n (src g w (solv g)) I :=
    ((contDiffOn_const.sub (contDiffOn_const.mul (warp_smooth cg))).mul cw).sub contDiffOn_const
  exact regT_smooth cf (by simpa using solv_smooth cg) (solv_left g) (solv_right g)
    h.slopes.1 h.slopes.2 h.control.qpos a.zero a.ct a.eqn

/-- On a fixed point each finite order of regularity gives the next one,
including the one-sided derivatives at the axes. -/
lemma bootstrap (a : Auxiliary g w T) (eg : EqOn g (nextG g w T) I)
    (ew : EqOn w (nextW T) I) :
    ContDiffOn ℝ ∞ (warp g) I ∧ ContDiffOn ℝ ∞ (solv g) I ∧ ContDiffOn ℝ ∞ w I := by
  have hi (n : ℕ) : ContDiffOn ℝ n g I ∧ ContDiffOn ℝ n w I := by
    induction n with
    | zero => simpa using And.intro h.cg h.cw
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ⟨(nextG_smooth (T := T) ih.1 ih.2).congr eg,
        (nextW_smooth (h.smooth_aux a ih.1 ih.2)).congr ew⟩
  exact ⟨contDiffOn_infty.mpr fun n => warp_smooth (hi n).1,
    contDiffOn_infty.mpr fun n => (solv_smooth (hi n).1).of_le (by simp),
    contDiffOn_infty.mpr fun n => (hi n).2⟩

lemma betaCont (T : ℝ → ℝ) : ContinuousOn (restoreBeta (warp g) (solv g) w T) I :=
  (beta_smooth (n := 0) (g := g) (w := w) (T := T)
    (by simpa using h.cg) (by simpa using h.cw)).continuousOn

lemma integral_eqs (a : Auxiliary g w T) (eg : EqOn g (nextG g w T) I)
    (ew : EqOn w (nextW T) I) : CenteredIntegrals (warp g) (solv g) w T := by
  have c := h.control
  refine ⟨fun x hx => c.gpos x (Ioo_subset_Icc_self hx), c.qpos,
    fun x hx => c.wpos x (Ioo_subset_Icc_self hx), c.warpCont, c.cq, h.cw, a.ct,
    solv_qIntegral g, ?_, fun x hx => ew (Ioo_subset_Icc_self hx), a.eqn⟩
  intro x hx
  exact congrArg (fun y => 3/14 + y/10000) (eg (Ioo_subset_Icc_self hx))

end Box

lemma int_small {F : ℝ → ℝ} {r x : ℝ} (hr : 0 ≤ r) (hx : x ∈ I)
    (hf : ∀ y ∈ I, |F y| ≤ r) : |∫ y in (0 : ℝ)..x, F y| ≤ r := by
  have hlt : |x - 0| ≤ 1 := by simpa [abs_le] using hx
  rw [← Real.norm_eq_abs]
  apply le_trans _ (mul_le_of_le_one_right hr hlt)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hs : uIcc 0 x ⊆ I := uIcc_subset_Icc (by norm_num) hx
  rw [Real.norm_eq_abs]
  exact hf y (hs (uIoc_subset_uIcc hy))

end FP

namespace FP
local notation "I" => Icc (-1 : ℝ) 1

lemma step_maps (g w : ℝ → ℝ) (h : Box g w) :
    ∃ a b, Box a b ∧ step g w a b := by
  obtain ⟨T, t⟩ := h.exists_aux
  have c := h.control
  have bt := t_bound t
  have bb := beta_bound c.gabs c.wabs h.center.1 h.center.2 (bt 0 (by norm_num))
  have mb := c.wr.bound (h.betaCont T) bb
  refine ⟨nextG g w T, nextW T, ⟨?_, ?_, ?_, ?_⟩, T, t, rfl, rfl⟩
  · exact (h.betaCont T).sub continuousOn_const
  · exact (nextW_smooth (T := T) (n := 0) (by simpa using t.ct)).continuousOn
  · intro x hx
    unfold nextG
    exact (abs_sub _ _).trans (by linarith [bb x hx])
  · intro x hx
    unfold nextW
    constructor <;> linarith [abs_le.mp (int_small (by norm_num) hx bt)]

/-- A direct finite-difference estimate, without differentiating the map
on the Banach space. The bound for the first component is 0.94692 d. -/
lemma step_lip (g w a b g' w' a' b' : ℝ → ℝ) (d : ℝ)
    (h : Box g w) (h' : Box g' w') (s : step g w a b) (s' : step g' w' a' b')
    (hd : 0 ≤ d) (dg : ∀ x ∈ I, |g x - g' x| ≤ d) (dw : ∀ x ∈ I, |w x - w' x| ≤ d)
    (x : ℝ) (hx : x ∈ I) : |a x - a' x| ≤ 0.96*d ∧ |b x - b' x| ≤ 0.96*d := by
  obtain ⟨T, t, rfl, rfl⟩ := s
  obtain ⟨T', t', rfl, rfl⟩ := s'
  have c := h.control
  have c' := h'.control
  have dq := solv_diff h.cg h'.cg dg
  have dq' := fun y hy => (dq y hy).1
  have df := c.srcDiff c' hd dg dw dq'
  have dt := t_diff t t' hd dq' df
  have z : (0:ℝ) ∈ I := by norm_num
  have d0 : |solv g 0 - solv g' 0| ≤ 0.0003*d := by simpa using dq' 0 z
  have dr : |deriv (solv g) 0 - deriv (solv g') 0| ≤ 0.0006*d := by
    rw [solv_deriv_eq h.cg 0 (by norm_num), solv_deriv_eq h'.cg 0 (by norm_num)]
    exact (dq 0 z).2
  have bt := t_bound t' 0 z
  have bb := beta_bound c'.gabs c'.wabs h'.center.1 h'.center.2 bt
  have db := beta_diff c.warpCont h.cw c'.warpCont h'.cw c.gabs c'.wabs h.center.1 bt hd
    (fun y hy => Control.warpDiff (dg y hy)) dw d0 dr (dt 0 z)
  have dm := c.wr.changeBound c'.wr (h.betaCont T) (h'.betaCont T') bb db
    (c.rhoDiff c' hd dw dq')
  constructor
  · unfold nextG
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith [db x hx])
  · have hi := uIcc_subset_Icc z hx
    have hi' := int_small (F := fun y => T y - T' y) (by positivity) hx dt
    rw [intervalIntegral.integral_sub (t.ct.mono hi).intervalIntegrable
      (t'.ct.mono hi).intervalIntegrable] at hi'
    unfold nextW
    rw [add_sub_add_left_eq_sub]
    linarith

#print axioms step_maps
#print axioms step_lip
end FP
