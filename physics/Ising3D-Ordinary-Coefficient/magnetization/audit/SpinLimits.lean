import Magnetization

/-! # Checking the spin interpretation of the ordinary-coefficient limit

The pressure uses all periodic side lengths. At fixed positive field the
even tori already give the bulk spin mean. Its right limit at zero agrees
both with the origin mean in growing plus cubes and with the limit
computed by finite integer counting.
-/

open IsingGalois Ising3D Magnetization Filter Topology

namespace PaperAudit

theorem spin_limits {K : ℝ} (hK : 0 < K) :
    let y := Real.exp (-4 * K)
    (∀ h : ℝ, Tendsto (fun L : ℕ => finitePressure (L + 1) K h) atTop (𝓝 (pressure3D y h))) ∧
    (∀ h : ℝ, 0 < h → HasDerivAt (pressure3D y) (magnetization y h) h ∧
      Tendsto (fun N => p2E_mag (2 * (N + 2)) K h) atTop (𝓝 (magnetization y h))) ∧
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧
    Tendsto (adcsPlusMag K) atTop (𝓝 (spontaneousMag y)) ∧
    Tendsto (fun n : ℕ =>
      let k := ⌊(n : ℝ) / (Real.exp (4 * K) - 1)⌋₊
      2 * (torusCoefficient n k : ℝ) /
        (((2 * n).choose n : ℝ) * ((n + k - 1).choose k : ℝ)))
      atTop (𝓝 (spontaneousMag y)) := by
  intro y
  have hy : y ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hc : couplingOf y = K := by
    dsimp [couplingOf, y]
    rw [Real.log_exp]
    ring
  have hsp : spontaneousMag y = spontaneousMagnetization K :=
    (chA_aux_spontaneousMag y hy.1 hy.2).trans (congrArg spontaneousMagnetization hc)
  refine ⟨fun h => ?_, fun h hh => ⟨?_, ?_⟩, (zero_field_remainder y hy.1 hy.2).1,
    ?_, spontaneous_magnetization_counting hK⟩
  · simpa only [hc] using pressure_in_magnetic_field.1 y hy h
  · exact (magnetization_formula y hy.1 hy.2 h hh.ne').2.differentiableAt.hasDerivAt
  · simpa only [torusMag_eq, hc] using tendsto_torusMag hy hh
  · rw [hsp]
    exact tendsto_adcsPlusMag hK.le

open MeasureTheory

/-- Proposition 3.3 on the full closed interval, using the paper's
uniform angular measure at the zero-temperature endpoint. -/
theorem all_moments {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    rowMass n * (row n).eval y =
      ∫ z : Circle, ((1 + (z : ℂ).re)/2)^n ∂(if y = 0 then uniformPhase else exAG_mu (p2F_K y)) := by
  rcases hy.1.eq_or_lt with h | h
  · subst y
    have hr := reference_moment n
    rw [← uniformPhase_map, integral_map (show Measurable fold by unfold fold; fun_prop).aemeasurable
      (continuous_pow n).aestronglyMeasurable] at hr
    rw [ite_eq_left rfl, row_zero hn, mul_one]
    exact hr.symm
  · rw [ite_eq_right h.ne', eval_row_integral h hy.2 hn, mul_div_cancel₀ _ (rowMass_pos n).ne',
      exAG_integral_nu _ _ (continuous_pow n).aestronglyMeasurable]

end PaperAudit

#print axioms PaperAudit.spin_limits
#print axioms PaperAudit.all_moments
