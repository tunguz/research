import Comparison

open Set
open scoped ContDiff
set_option autoImplicit false

namespace PC3461.NegativeGronwall

/-- The quotient by distance to a simple left zero has a positive lower bound
on every compact initial segment ending before the other axis. -/
theorem lower {a b t : ℝ} {Q : ℝ → ℝ} (hab : a < b) (ht : t ∈ Ioo a b)
    (hq : ContDiffOn ℝ ∞ Q (Icc a b)) (qa : Q a = 0)
    (qs : 0 < derivWithin Q (Icc a b) a) (qp : ∀ x ∈ Ioo a b, 0 < Q x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo a t, δ*(x-a) ≤ Q x := by
  let g := Function.update (slope Q a) a (derivWithin Q (Icc a b) a)
  have gc : ContinuousOn g (Icc a b) := by
    intro x hx
    by_cases he : x = a
    · subst x
      have hd := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hq
      exact continuousWithinAt_update_same.mpr
        (hasDerivWithinAt_iff_tendsto_slope.mp (hd.1 a hx).hasDerivWithinAt)
    · apply (continuousWithinAt_update_of_ne he).mpr
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.2 he)).smul
        ((hq.continuousOn x hx).sub continuousWithinAt_const)
  have eq (x : ℝ) (hx : a < x) : g x = Q x / (x - a) := by
    simp only [g, Function.update_of_ne hx.ne', slope_def_field, qa, sub_zero]
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1.le)
    (gc.mono (Icc_subset_Icc le_rfl ht.2.le))
  refine ⟨g y, ?_, ?_⟩
  · rcases hy.1.eq_or_lt with he|he
    · simpa only [← he, g, Function.update_self] using qs
    · rw [eq y he]
      exact div_pos (qp y ⟨he, hy.2.trans_lt ht.2⟩) (sub_pos.mpr he)
  · intro x hx
    rw [← le_div_iff₀ (sub_pos.mpr hx.1), ← eq x hx.1]
    exact hm (Ioo_subset_Icc_self hx)

/-- A nonnegative error with zero initial value vanishes if its increments
are bounded by the length of the step times a fixed constant times any
upper bound on the error from the initial point. -/
theorem vanish {a b C : ℝ} {f : ℝ → ℝ} (hab : a < b) (hc : 0 < C)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) (ha : f a = 0)
    (h : ∀ x ∈ Ioo a b, ∀ M : ℝ, (∀ y ∈ Icc a x, f y ≤ M) →
      ∀ s ∈ Icc a x, f x ≤ f s + C*M*(x-s)) :
    ∀ x ∈ Icc a b, f x = 0 := by
  let δ := 1 / (2*C)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C * δ = 1 / 2 := by unfold δ; field_simp
  have step (n : ℕ) : ∀ t ∈ Ico a b, t ≤ a + (n : ℝ)*δ → f t = 0 := by
    induction n with
    | zero =>
      intro t ht hu
      simp only [Nat.cast_zero, zero_mul, add_zero] at hu
      rw [le_antisymm hu ht.1, ha]
    | succ n ih =>
      intro t ht hu
      let s := a + (n : ℝ)*δ
      have sa : a ≤ s := le_add_of_nonneg_right (by positivity)
      have tu : t ≤ s + δ := by rw [Nat.cast_succ] at hu; unfold s; linarith
      obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
        (hf.mono (Icc_subset_Icc le_rfl ht.2.le))
      have top : f t ≤ f x := hm (right_mem_Icc.mpr ht.1)
      have xb : x < b := hx.2.trans_lt ht.2
      refine le_antisymm (top.trans ?_) (hn t ⟨ht.1, ht.2.le⟩)
      rcases le_or_gt x s with hs|hs
      · exact (ih x ⟨hx.1, xb⟩ hs).le
      · have fs := ih s ⟨sa, hs.trans xb⟩ le_rfl
        have bound : ∀ y ∈ Icc a x, f y ≤ f x :=
          fun _ hy => hm ⟨hy.1, hy.2.trans hx.2⟩
        have hv := h x ⟨sa.trans_lt hs, xb⟩ (f x) bound s ⟨sa, hs.le⟩
        rw [fs] at hv
        have cv := mul_le_mul_of_nonneg_left (show x-s ≤ δ by linarith [hx.2])
          (mul_nonneg hc.le (hn x ⟨hx.1, xb.le⟩))
        linarith [congrArg (fun z : ℝ => z * f x) hδ]
  have inner : EqOn f (fun _ => 0) (Ioo a b) := by
    intro x hx
    obtain ⟨n, hn'⟩ := exists_nat_gt ((x-a)/δ)
    exact step n x ⟨hx.1.le, hx.2⟩ (by linarith [(div_lt_iff₀ hd).mp hn'])
  exact fun _ hx => inner.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne]) hx

#print axioms lower
#print axioms vanish

end PC3461.NegativeGronwall
