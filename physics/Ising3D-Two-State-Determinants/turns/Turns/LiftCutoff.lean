import Turns.LiftDimension
import Turns.RationalJet

/-!
# Fits through 75 which necessarily break down

Vary the multiplier in a punctured neighborhood of 1/4, and compensate by
varying the 24 turns. The implicit function theorem gives the fit. Only a
finite set of multipliers could satisfy the full series, so the neighborhood
can be chosen to avoid every other possible exact multiplier.
-/

noncomputable section
namespace Turns.Lift
open Filter Topology Walk

private theorem scaled_jet (x : Fin 96 → ℂ) (r : ℂ) (h : jet74 x = r • target74)
    (n : ℕ) (hn : n ≤ 75) : logAt x n = r * algebraMap ℚ ℂ (Pressure.coeff n) := by
  by_cases hz : n = 0
  · subst n
    rw [logAt, PowerSeries.coeff_smul, Walk.ct_zero, smul_zero, Pressure.coeff_zero,
      map_zero, mul_zero]
  by_cases ht : n = 2
  · subst n
    rw [logAt_two, Pressure.coeff_two, map_zero, mul_zero]
  by_cases ho : n % 2 = 1
  · rw [logAt_odd _ _ ho, show n = 2*(n/2)+1 by omega, Pressure.coeff_odd, map_zero, mul_zero]
  let i : Fin 36 := ⟨n / 2 - 2, by omega⟩
  rw [show n = 2*i.val+4 by dsimp [i]; omega]
  exact congrFun h i

/-- The multiplier may be prescribed arbitrarily near 1/4. -/
theorem near_quarter :
    ∀ᶠ μ : ℂ in 𝓝 (1 / 4), ∃ x : Fin 96 → ℂ, Through 75 μ (Unit.blocks x) := by
  obtain ⟨x,_,_,_,_,_,chart,hx,he,hj,_⟩ := pressure74_local
  have ht := chart.map_source hx
  rw [he] at ht
  let r (μ : ℂ) := (1/4 : ℂ) / μ
  have hr : Tendsto r (𝓝 (1/4)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1/4 : ℂ))).div
      (tendsto_id : Tendsto (id : ℂ → ℂ) (𝓝 (1/4)) (𝓝 (1/4))) (by norm_num)
    rw [div_self (by norm_num : (1/4 : ℂ) ≠ 0)] at h
    exact h
  have hlim : Tendsto (fun μ => (r μ • target74, (0 :
      LinearMap.ker (pressureJacobian 36 x).mulVecLin))) (𝓝 (1/4)) (𝓝 (target74, 0)) := by
    simpa only [one_smul] using (hr.smul (tendsto_const_nhds (x := target74))).prodMk_nhds
      (tendsto_const_nhds (x := (0 : LinearMap.ker (pressureJacobian 36 x).mulVecLin)))
  filter_upwards [hlim.eventually (chart.open_target.mem_nhds ht),
    eventually_ne_nhds (by norm_num : (1 / 4 : ℂ) ≠ 0)] with μ hμ hn
  let y := chart.symm (r μ • target74, 0)
  have hy : jet74 y = r μ • target74 := by
    rw [← hj, show chart y = (r μ • target74, 0) from chart.right_inv hμ]
  refine ⟨y, (through_iff _ _ _).mpr ?_⟩
  intro k hk
  have ha := scaled_jet y (r μ) hy k hk
  rw [logAt, PowerSeries.coeff_smul, smul_eq_mul] at ha
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map]
  change μ * _ = algebraMap ℚ ℂ (Pressure.coeff k)
  dsimp [r] at ha
  field_simp at ha
  rwa [mul_comm]

/-- A common finite upper order N witnesses the failure, for every nearby
multiplier other than 1/4 and even if all transition blocks may be chosen. -/
theorem false_fits_near_quarter :
    ∃ N : ℕ, ∀ᶠ μ : ℂ in 𝓝 (1/4), μ ≠ 1/4 →
      (∃ x : Fin 96 → ℂ, Through 75 μ (Unit.blocks x)) ∧
      (∀ T : Blocks ℂ, ¬ Through N μ T) := by
  obtain ⟨N,s,hN⟩ := Rational.finite_jet
  have avoid : ∀ᶠ μ : ℂ in 𝓝 (1/4), ∀ q ∈ s, algebraMap ℚ ℂ q = μ → μ = 1/4 := by
    apply (Finset.eventually_all s).mpr
    intro q _
    by_cases h : (1/4 : ℂ) = algebraMap ℚ ℂ q
    · exact Eventually.of_forall fun _ he => he.symm.trans h.symm
    filter_upwards [eventually_ne_nhds h] with μ hμ he using (hμ he.symm).elim
  refine ⟨N, ?_⟩
  filter_upwards [near_quarter, avoid] with μ hf ha hn
  refine ⟨hf, fun T ht => ?_⟩
  obtain ⟨_, q, hq, he⟩ := hN μ T ht
  exact hn (ha q hq he)

/-- Explicit sequence of positive rational multipliers exhibiting the gap. -/
theorem rational_false_fits :
    ∀ᶠ n : ℕ in atTop, ∃ x : Fin 96 → ℂ,
      Through 75 (1/4 + 1/((n : ℂ)+1)) (Unit.blocks x) ∧
      ∀ T : Blocks ℂ, ¬ IsingIdentity (1/4 + 1/((n : ℂ)+1)) T := by
  obtain ⟨N,h⟩ := false_fits_near_quarter
  have ht : Tendsto (fun n : ℕ => (1/4 : ℂ) + 1/((n : ℂ)+1)) atTop (𝓝 (1/4)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1/4 : ℂ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
  filter_upwards [ht.eventually h] with n hn
  have hnz : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  obtain ⟨⟨x,hx⟩,hno⟩ := hn (by simpa using (one_div_ne_zero hnz))
  exact ⟨x,hx,fun T he => hno T ((through_iff _ _ _).mpr
    (fun k _ => congrArg (PowerSeries.coeff k) he))⟩

theorem cutoff_lower_bound (N : ℕ)
    (h : ∀ μ : ℂ, ∀ x : Fin 96 → ℂ, Through N μ (Unit.blocks x) →
       IsingIdentity μ (Unit.blocks x)) : 76 ≤ N := by
  by_contra! hn
  obtain ⟨n,x,hx,hno⟩ := rational_false_fits.exists
  exact hno _ (h _ x (fun k hk hN => hx k hk (by omega)))

end Turns.Lift
