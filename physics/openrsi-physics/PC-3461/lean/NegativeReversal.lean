import NegativeNormalization

/- Reversing the choice of first axis preserves the scalar parameters.
   The one-sided slopes swap and change sign. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false

namespace PC3461.NegativeReversal
open Negative PositiveReduction

variable {Λ c K a b : ℝ} {G P Q : ℝ → ℝ}
local notation "I" => Icc a b
local notation "J" => Ioo a b

theorem reflect (h : System Λ c K a b G P Q) :
    System Λ c K a b (fun x => G (a+b-x)) (fun x => P (a+b-x)) (fun x => Q (a+b-x)) ∧
    derivWithin (fun x => Q (a+b-x)) I a = -derivWithin Q I b ∧
    derivWithin (fun x => Q (a+b-x)) I b = -derivWithin Q I a := by
  let φ := fun x => a+b-x
  change System Λ c K a b (G ∘ φ) (P ∘ φ) (Q ∘ φ) ∧
    derivWithin (Q ∘ φ) I a = -derivWithin Q I b ∧
    derivWithin (Q ∘ φ) I b = -derivWithin Q I a
  have hφ : ContDiff ℝ ∞ φ := by unfold φ; fun_prop
  have hd (x : ℝ) : HasDerivAt φ (-1) x := (hasDerivAt_id' x).const_sub (a+b)
  have hl : φ a = b := by unfold φ; ring
  have hr : φ b = a := by unfold φ; ring
  have mi : MapsTo φ I I := by
    intro x hx
    unfold φ
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have mj : MapsTo φ J J := by
    intro x hx
    unfold φ
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have slope (x : ℝ) (hx : x ∈ I) :
      derivWithin (Q ∘ φ) I x = -derivWithin Q I (φ x) := by
    have d := (h.cq.differentiableOn (by simp) _ (mi hx)).hasDerivWithinAt
    have e := d.comp x (hd x).hasDerivWithinAt mi
    simpa only [mul_neg_one] using e.derivWithin (uniqueDiffOn_Icc h.ordered x hx)
  have left := slope a (left_mem_Icc.mpr h.ordered.le)
  have right := slope b (right_mem_Icc.mpr h.ordered.le)
  rw [hl] at left
  rw [hr] at right
  refine ⟨⟨h.ordered, h.cg.comp hφ.contDiffOn mi, h.cp.comp hφ.contDiffOn mi,
    h.cq.comp hφ.contDiffOn mi, fun _ hx => h.pg _ (mi hx), fun _ hx => h.pp _ (mi hx),
    fun _ hx => h.pq _ (mj hx), by simp [hl, h.qb], by simp [hr, h.qa],
    ?_, ?_, ?_, ?_, ?_⟩, left, right⟩
  · rw [left]
    exact neg_pos.mpr h.lb
  · rw [right]
    exact neg_neg_of_pos h.la
  · intro x hx
    refine (((h.acc _ (mj hx)).comp x (hd x)).fun_neg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply, mul_neg_one, neg_neg]
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simpa only [mul_neg_one, Function.comp_apply] using ((dif h.cq (mj hy)).comp y (hd y)).deriv
  · intro x hx
    refine (((h.u _ (mj hx)).comp x (hd x)).fun_neg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply, mul_neg_one, neg_neg]
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [((dif h.cg (mj hy)).comp y (hd y)).deriv]
      simp only [Function.comp_apply, mul_one, neg_div, mul_neg]
  · intro x hx
    refine (((h.v _ (mj hx)).comp x (hd x)).fun_neg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Function.comp_apply, mul_neg_one, neg_neg]
    · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [((dif h.cp (mj hy)).comp y (hd y)).deriv]
      simp only [Function.comp_apply, mul_one, neg_div, mul_neg]

theorem reflect_iff :
    System Λ c K a b G P Q ↔
      System Λ c K a b (fun x => G (a+b-x)) (fun x => P (a+b-x)) (fun x => Q (a+b-x)) := by
  refine ⟨fun h => (reflect h).1, fun h => ?_⟩
  simpa only [sub_sub_cancel] using (reflect h).1

#print axioms reflect
#print axioms reflect_iff
end PC3461.NegativeReversal
