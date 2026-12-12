/- Unconditional existence at Λ = -1, amplitude 1/10000. -/
open _root_.PC3461.FP

theorem analytic_existence : AnalyticExistence := by
  obtain ⟨g, w, _, _, h, ⟨T, t, rfl, rfl⟩, eg, ew⟩ := fixed_in_box step step_maps step_lip
  obtain ⟨cg, cq, cw⟩ := h.bootstrap t eg ew
  exact ⟨warp g, solv g, w, T, h.integral_eqs t eg ew, cg, cq, cw, solv_left g, solv_right g,
    h.control.gsmall, h.wb⟩

/-- A regular vacuum solution at negative cosmological constant whose
warp factor cannot agree with any affine function on the closed interval. -/
theorem non_affine_exists :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧ VacuumEquations (-1) (-1) 1 d ∧
      iteratedDeriv 3 d.gamma 0 = d.gamma 0 / 10000 ∧ 0 < iteratedDeriv 3 d.gamma 0 ∧
      ¬ ∃ u v : ℝ, EqOn d.gamma (fun x => u + v * x) (Icc (-1) 1) := by
  obtain ⟨d, reg, vac, center⟩ := witness_of_fixed_point analytic_existence
  have hp : 0 < iteratedDeriv 3 d.gamma 0 := by
    rw [center]
    exact div_pos (reg.gamma_positive 0 (by norm_num)) (by norm_num)
  refine ⟨d, reg, vac, center, hp, ?_⟩
  intro aff
  exact hp.ne' (affine_third_zero (x := 0) (by norm_num) aff)

/-- Negation of the registered proposition with the original definitions. -/
theorem not_affine_target : ¬ AffineTarget :=
  fixed_point_refutes_target analytic_existence

#check non_affine_exists
#check not_affine_target
#print axioms analytic_existence
#print axioms non_affine_exists
#print axioms not_affine_target
