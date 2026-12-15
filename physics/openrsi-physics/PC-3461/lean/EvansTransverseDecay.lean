import EvansTransverseResponse

/-! The responses of the ingoing and reflecting solutions vanish in
the five triangular observables at the corresponding ends. The moving
gauge response can do so only for the zero displacement. -/
open Set Filter Topology Matrix
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans

theorem radialEnd_eventually (b : Side) : ∀ᶠ y in radialEnd b, y ∈ radialInterval b := by
  cases b
  · exact Ioc_mem_nhdsGT zero_lt_one
  · exact eventually_ge_atTop _

theorem compactRadius_limit (b : Side) :
    ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ Tendsto compactRadius (radialEnd b) (𝓝 e) := by
  cases b
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h := ((tendsto_const_nhds (x := (7:ℝ))).div ((hz.const_mul 5).add_const 7)
      (by norm_num)).const_sub 1
    norm_num at h
    exact h
  · refine ⟨1, Or.inr rfl, ?_⟩
    have hz := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h := ((hz.const_mul 7).div ((hz.const_mul 7).const_add 5) (by norm_num)).const_sub 1
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    unfold compactRadius
    field_simp

theorem physicalSum_decay (b : Side) (s : Rate) (a : Amplitude) (i : Fin 20) (n : ℕ) :
    Tendsto (fun y : ℝ => (y⁻¹)^n * physicalSum b s a y i) (radialEnd b) (𝓝 0) := by
  cases b
  · exact physicalSum_horizon s a n i
  · have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (n+2)).mul (physicalSum_infinity s a i)
    rw [zero_pow (by omega : n+2 ≠ 0), zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    rw [pow_add]
    field_simp

theorem movedJet_decay (b : Side) (s : Rate) (a g : Amplitude)
    (he : EqOn (physicalSum b s a) (movedJet (w s) g) (radialInterval b)) :
    g = 0 := by
  have : (radialEnd b).NeBot := by cases b <;> unfold radialEnd <;> infer_instance
  have hv := radialEnd_eventually b
  have hi := hv.mono fun _ hy => radial_positive hy
  obtain ⟨e,he',ht⟩ := compactRadius_limit b
  have hm (i : Fin 20) (n : ℕ) :
      Tendsto (fun y : ℝ => (y⁻¹)^n * movedJet (w s) g y i) (radialEnd b) (𝓝 0) := by
    refine (physicalSum_decay b s a i n).congr' ?_
    filter_upwards [hv] with y hy
    rw [he hy]
  have h (i : Fin 20) : Tendsto (fun y => movedJet (w s) g y i) (radialEnd b) (𝓝 0) := by
    simpa using hm i 0
  have hw (i : Fin 20) : Tendsto (fun y => radialWeight y * movedJet (w s) g y i)
      (radialEnd b) (𝓝 0) := by
    simpa only [radialWeight, add_mul, one_mul, mul_assoc, pow_one, mul_zero, add_zero]
      using (h i).add ((hm i 1).const_mul (7/5))
  have hb : Continuous fibre := by unfold fibre; fun_prop
  have hr : Continuous radialCoeff := by unfold radialCoeff lapseRatio fibre; fun_prop
  have hc : Continuous lapseRatio := by unfold lapseRatio; fun_prop
  have g0 : g 0 = 0 := by
    have hlim := (hw 4).congr' (hi.mono fun _ hy => movedJet_radial _ g hy)
    have hz := tendsto_nhds_unique ((hr.continuousAt.tendsto.comp ht).mul_const (g 0)) hlim
    refine (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ?_ (Real.sqrt_pos.mpr ?_).ne')
    · rcases he' with rfl | rfl <;> norm_num [fibre]
    · rcases he' with rfl | rfl <;> norm_num [lapseRatio]
  have g3 : g 3 = 0 := by
    have hlim := (h 8).congr' (Eventually.of_forall fun y => (movedJet_shear _ g y g0).1)
    have hz : g 3 / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have g4 : g 4 = 0 := by
    have hlim := (h 9).congr' (Eventually.of_forall fun y => (movedJet_shear _ g y g0).2)
    have hz : g 4 / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith
  have g1 : g 1 = 0 := by
    have hmul := ((hb.continuousAt.tendsto.comp ht).const_mul (19/14)).mul (hw 2)
    rw [mul_zero] at hmul
    have hlim := hmul.congr' (hi.mono fun _ hy => movedJet_time _ g hy g0 g3)
    have hz := tendsto_nhds_unique ((hc.continuousAt.tendsto.comp ht).neg.mul_const (g 1)) hlim
    refine (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr ?_)
    rcases he' with rfl | rfl <;> norm_num [lapseRatio]
  have g2 : g 2 = 0 := by
    have hlim := (h 5).congr' (hi.mono fun _ hy => movedJet_hopf _ g hy g0 g1 g4)
    have hz := tendsto_nhds_unique ((hb.continuousAt.tendsto.comp ht).mul_const (g 2)) hlim
    refine (mul_eq_zero.mp hz).resolve_left ?_
    unfold fibre
    positivity
  funext i
  fin_cases i <;> assumption

#print axioms compactRadius_limit
#print axioms physicalSum_decay
#print axioms movedJet_decay
end PC3461.Evans
