/- Estimates for the centered source of the singular integral.
All constants here are rational. -/
namespace FP
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1

def warp (g : ℝ → ℝ) (x : ℝ) := 3/14 + g x/10000
def rhsForce (g w : ℝ → ℝ) (x : ℝ) := (6 - 28 * warp g x) * w x
def src (g w Q : ℝ → ℝ) (x : ℝ) := rhsForce g w x - restoreAlpha (warp g) Q w
def rho (Q w : ℝ → ℝ) (x : ℝ) := Q x ^ 3 * w x

structure Box (g w : ℝ → ℝ) : Prop where
  cg : ContinuousOn g I
  cw : ContinuousOn w I
  gb : ∀ x ∈ I, |g x| ≤ 1
  wb : ∀ x ∈ I, 0.5 ≤ w x ∧ w x ≤ 1.5

structure Control (g w Q : ℝ → ℝ) : Prop extends Box g w where
  cq : ContinuousOn Q I
  qb : ∀ x ∈ I, 1/3 * (1-x^2) ≤ Q x ∧ Q x ≤ 0.36 * (1-x^2)

namespace Control
variable {g w Q g' w' Q' : ℝ → ℝ}
variable (h : Control g w Q) (h' : Control g' w' Q')
include h

lemma gsmall (x : ℝ) (hx : x ∈ I) : |warp g x - 3/14| ≤ 0.0001 := by
  unfold warp
  rw [add_sub_cancel_left, abs_div]
  norm_num
  linarith [h.gb x hx]

lemma gpos (x : ℝ) (hx : x ∈ I) : 0 < warp g x := by
  linarith [abs_le.mp (h.gsmall x hx)]

lemma gabs (x : ℝ) (hx : x ∈ I) : |warp g x| ≤ 0.22 := by
  rw [abs_of_pos (h.gpos x hx)]
  linarith [abs_le.mp (h.gsmall x hx)]

lemma wpos (x : ℝ) (hx : x ∈ I) : 0 < w x := by linarith [(h.wb x hx).1]
lemma wabs (x : ℝ) (hx : x ∈ I) : |w x| ≤ 1.5 := by
  rw [abs_of_pos (h.wpos x hx)]
  exact (h.wb x hx).2

lemma qnonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ Q x := by
  nlinarith [(h.qb x hx).1, mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

lemma qpos (x : ℝ) (hx : x ∈ J) : 0 < Q x := by
  nlinarith [(h.qb x (Ioo_subset_Icc_self hx)).1,
    mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

lemma wq : Weight (fun x => Q x ^ 3) :=
  ⟨h.cq.pow 3, fun x hx => pow_pos (h.qpos x hx) 3⟩

lemma wr : Weight (rho Q w) :=
  ⟨(h.cq.pow 3).mul h.cw, fun x hx => mul_pos (pow_pos (h.qpos x hx) 3)
    (h.wpos x (Ioo_subset_Icc_self hx))⟩

lemma warpCont : ContinuousOn (warp g) I :=
  continuousOn_const.add (h.cg.div_const _)

lemma rhsForceCont : ContinuousOn (rhsForce g w) I :=
  (continuousOn_const.sub (continuousOn_const.mul h.warpCont)).mul h.cw

lemma srcCont : ContinuousOn (src g w Q) I :=
  h.rhsForceCont.sub continuousOn_const

lemma rhsForceSmall (x : ℝ) (hx : x ∈ I) : |6 - 28 * warp g x| ≤ 0.0028 := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (h.gsmall x hx)]

lemma rhsForceBound (x : ℝ) (hx : x ∈ I) : |rhsForce g w x| ≤ 0.0042 :=
  (absProd (h.rhsForceSmall x hx) (h.wabs x hx)).trans (by norm_num)

lemma srcBound (x : ℝ) (hx : x ∈ I) : |src g w Q x| ≤ 0.0084 := by
  have ha : |restoreAlpha (warp g) Q w| ≤ 0.0042 := h.wq.bound h.rhsForceCont h.rhsForceBound
  exact (abs_sub _ _).trans (by linarith [h.rhsForceBound x hx])

lemma srcZero : (∫ y in (-1 : ℝ)..1, Q y ^ 3 * src g w Q y) = 0 :=
  h.wq.centered h.rhsForceCont

omit h in
lemma warpDiff {x d : ℝ} (dg : |g x - g' x| ≤ d) :
    |warp g x - warp g' x| ≤ d / 10000 := by
  simp only [warp, add_sub_add_left_eq_sub, ← sub_div, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 10000)]
  exact div_le_div_of_nonneg_right dg (by norm_num)

variable {d : ℝ} (hd : 0 ≤ d)
    (dg : ∀ x ∈ I, |g x - g' x| ≤ d)
    (dw : ∀ x ∈ I, |w x - w' x| ≤ d)
    (dq : ∀ x ∈ I, |Q x - Q' x| ≤ 0.0003 * (1-x^2) * d)

include h' hd dq in
lemma cubeDiff (x : ℝ) (hx : x ∈ I) : |Q x ^ 3 - Q' x ^ 3| ≤ Q x ^ 3 * (0.004*d) := by
  have hq := h.qnonneg x hx
  have hq' := h'.qnonneg x hx
  have hcomp : Q' x ≤ 1.08 * Q x := by linarith [(h.qb x hx).1, (h'.qb x hx).2]
  have d1 : |Q x - Q' x| ≤ 0.0009 * Q x * d := by
    exact (dq _ hx).trans (mul_le_mul_of_nonneg_right (by linarith [(h.qb x hx).1]) hd)
  have d2 : |Q x ^ 2 + Q x * Q' x + Q' x ^ 2| ≤ 4 * Q x ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hcomp hq,
      pow_le_pow_left₀ hq' hcomp 2, sq_nonneg (Q x)]
  rw [show Q x ^ 3 - Q' x ^ 3 = (Q x - Q' x)*(Q x ^ 2 + Q x*Q' x + Q' x ^ 2) by ring]
  apply (absProd d1 d2).trans
  linarith [show 0 ≤ Q x ^ 3 * d by positivity]

include h' hd dw dq in
lemma rhoDiff (x : ℝ) (hx : x ∈ I) : |rho Q w x - rho Q' w' x| ≤ rho Q w x * (2.02*d) := by
  have hp := pow_nonneg (h.qnonneg x hx) 3
  have he := diffProd (abs_of_nonneg hp).le (h'.wabs x hx) (h.cubeDiff h' hd dq x hx) (dw x hx)
  apply he.trans
  unfold rho
  linarith [mul_le_mul_of_nonneg_left (h.wb x hx).1 (mul_nonneg hp hd), mul_nonneg hp hd]

include h' dg dw in
lemma rhsForceDiff (x : ℝ) (hx : x ∈ I) : |rhsForce g w x - rhsForce g' w' x| ≤ 0.007*d := by
  have dc : |(6-28*warp g x)-(6-28*warp g' x)| ≤ 0.0028*d := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (warpDiff (dg x hx))]
  apply (diffProd (h.rhsForceSmall x hx) (h'.wabs x hx) dc (dw x hx)).trans
  linarith

include h' hd dg dw dq in
lemma srcDiff (x : ℝ) (hx : x ∈ I) : |src g w Q x - src g' w' Q' x| ≤ 0.015*d := by
  have df := h.rhsForceDiff h' dg dw
  have da : |restoreAlpha (warp g) Q w - restoreAlpha (warp g') Q' w'| ≤
      0.007*d + 0.004*d*(2*0.0042) :=
    h.wq.changeBound h'.wq h.rhsForceCont h'.rhsForceCont h'.rhsForceBound df (h.cubeDiff h' hd dq)
  unfold src
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith [df x hx])

end Control
end FP
