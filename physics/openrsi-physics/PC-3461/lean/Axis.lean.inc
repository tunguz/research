/-- Scalar hypotheses for the reconstruction on [a,b]. No assumptions about
period vectors, conical defects or matrix derivatives are needed. -/
structure AxisData (a b : ℝ) (G P D om : ℝ → ℝ) : Prop where
  ordered : a < b
  smoothG : ContDiffOn ℝ ∞ G (Icc a b)
  smoothP : ContDiffOn ℝ ∞ P (Icc a b)
  smoothD : ContDiffOn ℝ ∞ D (Icc a b)
  smoothOm : ContDiffOn ℝ ∞ om (Icc a b)
  posG : ∀ x ∈ Icc a b, 0 < G x
  posP : ∀ x ∈ Icc a b, 0 < P x
  posD : ∀ x ∈ Ioo a b, 0 < D x
  zeroL : D a = 0
  zeroR : D b = 0
  slopeL : 0 < derivWithin D (Icc a b) a
  slopeR : derivWithin D (Icc a b) b < 0
  twist : om a < om b

section Axis
variable {a b e : ℝ} {G P D om : ℝ → ℝ}

/-- Fix a vector before differentiating its squared norm. -/
def axisVector (t w : ℝ) : Fin 2 → ℝ := ![-w * t, t]

theorem axisNorm_formula (G P D om : ℝ → ℝ) (t w : ℝ) :
    (horizonData G P D om).axisNormSquared (axisVector t w) =
      fun x => t^2 * (P x * (om x - w)^2 + D x / P x) := by
  funext x
  simp [OrbitData.axisNormSquared, OrbitData.gram, horizonData, axisVector,
    dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  ring

theorem AxisData.det_deriv (h : AxisData a b G P D om) (he : e ∈ Icc a b) :
    derivWithin (horizonData G P D om).determinant (Icc a b) e =
      derivWithin D (Icc a b) e := by
  exact derivWithin_congr (fun x hx => horizonData_det G P D om (h.posP x hx).ne')
    (horizonData_det G P D om (h.posP e he).ne')

theorem AxisData.norm_deriv (h : AxisData a b G P D om) (he : e ∈ Icc a b)
    (hz : D e = 0) (t : ℝ) :
    derivWithin ((horizonData G P D om).axisNormSquared (axisVector t (om e))) (Icc a b) e =
      t^2 * (derivWithin D (Icc a b) e / P e) := by
  have hp := (h.smoothP.differentiableOn (by simp) e he).hasDerivWithinAt
  have hd := (h.smoothD.differentiableOn (by simp) e he).hasDerivWithinAt
  have hw := (h.smoothOm.differentiableOn (by simp) e he).hasDerivWithinAt
  have hpe := (h.posP e he).ne'
  have hw2 := (hw.fun_sub (hasDerivWithinAt_const e (Icc a b) (om e))).fun_pow 2
  have hn := ((hp.fun_mul hw2).fun_add (hd.fun_div hp hpe)).const_mul (t^2)
  rw [axisNorm_formula, hn.derivWithin (uniqueDiffOn_Icc h.ordered e he)]
  simp [hz]
  field_simp
  simp

/-- The normalization uses the absolute value at either axis. -/
theorem AxisData.regular_axis (h : AxisData a b G P D om) (he : e ∈ Icc a b)
    (hz : D e = 0) (hr : derivWithin D (Icc a b) e ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ RegularAxis a b e (horizonData G P D om) (axisVector t (om e)) := by
  have hp := h.posP e he
  let t := 2 * Real.sqrt (P e) / |derivWithin D (Icc a b) e|
  have ht : 0 < t := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hp)) (abs_pos.2 hr)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · simp only [horizonData, hz, zero_div, add_zero]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hp.le (sq_nonneg _))
  · funext i
    fin_cases i <;>
      simp [horizonData, OrbitData.gram, axisVector, Matrix.mulVec_apply_eq_sum,
        Fin.sum_univ_two, hz] <;> ring
  · rw [h.det_deriv he, h.norm_deriv he hz t]
    dsimp [t]
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hp.le]
    field_simp
    ring

theorem horizonData_regular (h : AxisData a b G P D om) :
    RegularSphericalData a b (horizonData G P D om) := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr h.ordered.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr h.ordered.le
  have hpn : ∀ x ∈ Icc a b, P x ≠ 0 := fun x hx => (h.posP x hx).ne'
  refine ⟨h.ordered, h.smoothG, h.smoothP, h.smoothP.mul h.smoothOm,
    (h.smoothP.mul (h.smoothOm.pow 2)).add (h.smoothD.div h.smoothP hpn),
    h.posG, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    rw [horizonData_det G P D om (hpn x hxc)]
    exact ⟨h.posP x hxc, h.posD x hx⟩
  · rw [horizonData_det G P D om (hpn a ha), horizonData_det G P D om (hpn b hb)]
    exact ⟨h.zeroL, h.zeroR⟩
  · rw [h.det_deriv ha, h.det_deriv hb]
    exact ⟨h.slopeL, h.slopeR⟩
  · obtain ⟨u, hu, huAxis⟩ := h.regular_axis ha h.zeroL h.slopeL.ne'
    obtain ⟨v, hv, hvAxis⟩ := h.regular_axis hb h.zeroR h.slopeR.ne
    refine ⟨_, _, huAxis, hvAxis, ?_⟩
    change -om a * u * v - u * (-om b * v) ≠ 0
    rw [show -om a * u * v - u * (-om b * v) = u * v * (om b - om a) by ring]
    exact (mul_pos (mul_pos hu hv) (sub_pos.mpr h.twist)).ne'

/-- The scalar boundary assumptions from the construction imply the inputs of
the matrix regularity theorem. Strict twist follows from the angular ODE. -/
theorem axisData_of_profile {Q : ℝ → ℝ} {k : ℝ}
    (hab : a < b) (hG : ContDiffOn ℝ ∞ G (Icc a b))
    (hP : ContDiffOn ℝ ∞ P (Icc a b)) (hQ : ContDiffOn ℝ ∞ Q (Icc a b))
    (hom : ContDiffOn ℝ ∞ om (Icc a b))
    (pG : ∀ x ∈ Icc a b, 0 < G x) (pP : ∀ x ∈ Icc a b, 0 < P x)
    (pQ : ∀ x ∈ Ioo a b, 0 < Q x) (qa : Q a = 0) (qb : Q b = 0)
    (sa : 0 < derivWithin Q (Icc a b) a) (sb : derivWithin Q (Icc a b) b < 0)
    (hk : 0 < k) (hrot : ∀ x ∈ Ioo a b, HasDerivAt om (k / (G x * (P x)^2)) x) :
    AxisData a b G P (fun x => Q x / G x) om := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hs : ∀ e ∈ Icc a b, Q e = 0 →
      derivWithin (fun x => Q x / G x) (Icc a b) e = derivWithin Q (Icc a b) e / G e := by
    intro e he hz
    have hge := (pG e he).ne'
    have hdQ := (hQ.differentiableOn (by simp) e he).hasDerivWithinAt
    have hdG := (hG.differentiableOn (by simp) e he).hasDerivWithinAt
    rw [(hdQ.fun_div hdG hge).derivWithin (uniqueDiffOn_Icc hab e he), hz, zero_mul, sub_zero]
    field_simp
  refine ⟨hab, hG, hP, hQ.div hG (fun x hx => (pG x hx).ne'), hom, pG, pP,
    ?_, by simp [qa], by simp [qb], ?_, ?_, ?_⟩
  · exact fun x hx => div_pos (pQ x hx) (pG x ⟨hx.1.le, hx.2.le⟩)
  · rw [hs a ha qa]
    exact div_pos sa (pG a ha)
  · rw [hs b hb qb]
    exact div_neg_of_neg_of_pos sb (pG b hb)
  · have hmono : StrictMonoOn om (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) hom.continuousOn
      rw [interior_Icc]
      intro x hx
      have hxc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
      rw [(hrot x hx).deriv]
      exact div_pos hk (mul_pos (pG x hxc) (pow_pos (pP x hxc) _))
    exact hmono ha hb hab

end Axis

#print axioms horizonData_regular
#print axioms axisData_of_profile

