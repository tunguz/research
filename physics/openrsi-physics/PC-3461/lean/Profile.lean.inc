namespace Reduction

/-- Bounds and smoothness obtained from the fixed-point construction.
The ordinary derivatives in RestoreInput are interior derivatives. Here every
bound that includes an axis uses a derivative *within* the closed interval. -/
structure Enclosure (G Q w : ℝ → ℝ) : Prop where
  cg : ContDiffOn ℝ ∞ G (Icc (-1) 1)
  cq : ContDiffOn ℝ ∞ Q (Icc (-1) 1)
  cw : ContDiffOn ℝ ∞ w (Icc (-1) 1)
  g : ∀ x ∈ Icc (-1) 1, 0.21 < G x ∧ G x < 0.22
  a : ∀ x ∈ Icc (-1) 1, |derivWithin G (Icc (-1) 1) x| < 0.000017
  b : ∀ x ∈ Icc (-1) 1,
    |derivWithin (derivWithin G (Icc (-1) 1)) (Icc (-1) 1) x| < 0.000034
  q : ∀ x ∈ Icc (-1) 1, |Q x - 5/14 * (1-x^2)| ≤ 0.0003 * (1-x^2)
  r : ∀ x ∈ Icc (-1) 1, |derivWithin Q (Icc (-1) 1) x + 5/7*x| ≤ 0.0006

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Ioo (-1 : ℝ) 1
local notation "D" => fun f : ℝ → ℝ => derivWithin f (Icc (-1 : ℝ) 1)

namespace Enclosure
variable {G Q w : ℝ → ℝ} (e : Enclosure G Q w)

include e
theorem pg (x : ℝ) (hx : x ∈ I) : 0 < G x :=
  lt_trans (by norm_num) (e.g x hx).1

theorem pq (x : ℝ) (hx : x ∈ J) : 0 < Q x := by
  have hl := (abs_le.mp (e.q x (Ioo_subset_Icc_self hx))).1
  have hh := mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)
  nlinarith

theorem endpoints : Q (-1) = 0 ∧ Q 1 = 0 ∧ 0 < derivWithin Q I (-1) ∧
    derivWithin Q I 1 < 0 := by
  have ql := e.q (-1) (by norm_num)
  have qr := e.q 1 (by norm_num)
  have rl := abs_le.mp (e.r (-1) (by norm_num))
  have rr := abs_le.mp (e.r 1 (by norm_num))
  norm_num at ql qr
  exact ⟨ql, qr, by linarith, by linarith⟩

theorem rBound (x : ℝ) (hx : x ∈ I) : |derivWithin Q I x| < 0.72 := by
  have hr := abs_le.mp (e.r x hx)
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

theorem pBound (x : ℝ) (hx : x ∈ I) :
    0.32 < Jet.P G (D G) (D (D G)) Q (D Q) x ∧
    Jet.P G (D G) (D (D G)) Q (D Q) x < 0.35 := by
  have hq := abs_le.mp (e.q x hx)
  have hqq : |Q x| ≤ 0.4 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  exact reconstructBounds (e.g x hx) (e.a x hx) (e.b x hx) hqq (e.rBound x hx)

omit e in
private lemma smooth_d {F : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ F I) :
    ContDiffOn ℝ ∞ (derivWithin F I) I :=
  ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1))).mp hf).2

omit e in
private lemma d_interior {F : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ F I) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt F (derivWithin F I x) x :=
  (hf.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

theorem jet (h : RestoreInput G Q w) :
    Jet G (D G) (D (D G)) Q (D Q) (fun x => w x / 10000) := by
  have hA := smooth_d e.cg
  have hB := smooth_d hA
  have hR := smooth_d e.cq
  have hW : ContDiffOn ℝ ∞ (fun x => w x / 10000) I :=
    e.cw.div contDiffOn_const (by intros; norm_num)
  have eB (x : ℝ) (hx : x ∈ J) : derivWithin (derivWithin G I) I x = iteratedDeriv 2 G x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← (d_interior hA hx).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (d_interior e.cg hy).deriv.symm
  refine ⟨e.cg, hA, hB, e.cq, hR, hW, e.pg, e.pq, e.endpoints.1,
    fun _ hx => d_interior e.cg hx, fun _ hx => d_interior hA hx, ?_,
    fun _ hx => d_interior e.cq hx, ?_, ?_⟩
  · intro x hx
    rw [← mul_div_assoc]
    apply (h.gThird x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact eB y hy
  · intro x hx
    apply (h.qSecond x hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (d_interior e.cq hy).deriv.symm
  · intro x hx
    refine ((h.diffw x hx).hasDerivAt.div_const 10000).congr_deriv ?_
    dsimp
    rw [eB x hx, ← (d_interior e.cq hx).deriv]
    have q0 := (e.pq x hx).ne'
    field_simp
    linarith [restore_constant G Q w h x hx]

end Enclosure
end Reduction
