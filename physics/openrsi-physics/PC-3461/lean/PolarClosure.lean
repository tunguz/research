import PolarSlope

/- Recover the one-sided derivatives on a compact interval from
continuous interior rates, and bootstrap smoothness of an unknown
curve from a smooth right-hand side. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Polar
variable {a b : ℝ} {f g : ℝ → ℝ}

theorem extend (hab : a < b) (cf : ContinuousOn f (Icc a b))
    (cg : ContinuousOn g (Icc a b)) (h : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x := by
  have diff : DifferentiableOn ℝ f (Ioo a b) :=
    fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  rintro x ⟨l,r⟩
  rcases l.eq_or_lt with e|l
  · subst x
    have m := Ioo_mem_nhdsGT hab
    have hg : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 (g a)) := by
      apply ((cg a (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT hab)).tendsto.congr'
      filter_upwards [m] with x hx using (h x hx).deriv.symm
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv diff
      ((cf _ (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self) m hg).mono Icc_subset_Ici_self
  rcases r.eq_or_lt with e|r
  · subst x
    have m := Ioo_mem_nhdsLT hab
    have hg : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 (g b)) := by
      apply ((cg b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT hab)).tendsto.congr'
      filter_upwards [m] with x hx using (h x hx).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv diff
      ((cf _ (right_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self) m hg).mono Icc_subset_Iic_self
  exact (h x ⟨l,r⟩).hasDerivWithinAt

theorem of_rate (hab : a < b) (cf : ContinuousOn f (Icc a b))
    (cg : ContDiffOn ℝ ∞ g (Icc a b)) (h : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    ContDiffOn ℝ ∞ f (Icc a b) := by
  have d := extend hab cf cg.continuousOn h
  rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
  exact ⟨fun x hx => (d x hx).differentiableWithinAt,cg.congr
    (fun x hx => (d x hx).derivWithin (uniqueDiffOn_Icc hab x hx))⟩

theorem bootstrap (hab : a < b) (cf : ContinuousOn f (Icc a b))
    (cg : ∀ n : ℕ, ContDiffOn ℝ n f (Icc a b) → ContDiffOn ℝ n g (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) : ContDiffOn ℝ ∞ f (Icc a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => simpa using! cf
  | succ n ih =>
    have u := cg n ih
    have d := extend hab cf u.continuousOn h
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun x hx => (d x hx).differentiableWithinAt,by simp,u.congr
      (fun x hx => (d x hx).derivWithin (uniqueDiffOn_Icc hab x hx))⟩

#print axioms extend
#print axioms of_rate
#print axioms bootstrap
end PC3461.Polar
end
