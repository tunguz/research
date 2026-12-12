/-- Construct the angular twist by integration. Subtract a constant to
match the choice om(0) = 0 without requiring any smoothness off [a,b]. -/
theorem twist_exists_normalized {G P : ℝ → ℝ} {k a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ ∞ G (Icc a b)) (hp : ContDiffOn ℝ ∞ P (Icc a b))
    (pg : ∀ x ∈ Icc a b, 0 < G x) (pp : ∀ x ∈ Icc a b, 0 < P x) :
    ∃ om : ℝ → ℝ, om 0 = 0 ∧ ContDiffOn ℝ ∞ om (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt om (k / (G x * (P x)^2)) x := by
  let f := fun x => k / (G x * (P x)^2)
  have hf : ContDiffOn ℝ ∞ f (Icc a b) :=
    contDiffOn_const.div (hg.mul (hp.pow 2))
      (fun x hx => (mul_pos (pg x hx) (pow_pos (pp x hx) 2)).ne')
  let F := fun x => ∫ y in a..x, f y
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x := by
    intro x hx
    have : Fact (x ∈ Icc a b) := ⟨hx⟩
    have hc := hf.continuousOn
    apply intervalIntegral.integral_hasDerivWithinAt_right _
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hc x hx)
    exact (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hx)).intervalIntegrable
  have hF : ContDiffOn ℝ ∞ F (Icc a b) := by
    rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun x hx => (hd x hx).differentiableWithinAt,
      hf.congr (fun x hx => (hd x hx).derivWithin (uniqueDiffOn_Icc hab x hx))⟩
  refine ⟨fun x => F x - F 0, sub_self _, hF.sub contDiffOn_const, ?_⟩
  intro x hx
  exact ((hd x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).sub_const _

theorem twist_exists {G P : ℝ → ℝ} {k a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ ∞ G (Icc a b)) (hp : ContDiffOn ℝ ∞ P (Icc a b))
    (pg : ∀ x ∈ Icc a b, 0 < G x) (pp : ∀ x ∈ Icc a b, 0 < P x) :
    ∃ om : ℝ → ℝ, ContDiffOn ℝ ∞ om (Icc a b) ∧
      ∀ x ∈ Ioo a b, HasDerivAt om (k / (G x * (P x)^2)) x := by
  obtain ⟨om, _, hom, hrot⟩ := twist_exists_normalized (k := k) hab hg hp pg pp
  exact ⟨om, hom, hrot⟩

#print axioms twist_exists
