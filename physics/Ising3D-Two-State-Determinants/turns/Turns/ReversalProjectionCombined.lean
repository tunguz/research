import Turns.ReversalProjectionExtension
import Turns.ReversalProjectionSeparate
import Turns.ReversalDecayUltra

/-!
# Decay of the full logarithm forces the proper factor to evaluate to one

The integral terms z i below represent the full logarithm's parameter
coefficients after the parameter substitution and a fixed denominator
clearing. No analyticity near a pole, or bound on the pole order in i,
is required. The proof works via simultaneous precision in all Taylor
coefficients and then at infinity.
-/

noncomputable section
namespace Turns.Decay.PoleGroup
open PowerSeries Filter Topology Turns.Projection

variable {R K ι : Type*} [CommRing R] [Nontrivial R] [NormedField K]
    [IsUltrametricDist K] (G : PoleGroup R) (φ : R →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1)

include hφ in
theorem ultra_test_zero {z : ι → R⟦X⟧} {L : ℕ → K}
    (hz : ∀ i, z i ∈ G.split.ambient)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (j : ℕ) :
    HasSum (fun i => φ (coeff j (G.test (z i)))) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [G.uniform_project φ hφ hz hu hs hd he] with s h
  rw [dist_zero_right, ← map_sum, ← map_sum, ← G.test_sum (fun i _ => hz i)]
  change _ ∈ tolerance φ hφ he
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  have hp : PowerSeries.map (Ideal.Quotient.mk (tolerance φ hφ he))
      (G.split.part (∑ i ∈ s, z i)) = 0 := by
    ext n
    rw [coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem, G.part_sum (fun i _ => hz i),
      map_sum]
    change ‖φ _‖ < ε
    rw [map_sum]
    exact h n
  rw [(G.test_zero_iff (G.split.ambient.sum_mem (fun i _ => hz i)) _).mp hp, map_zero]

variable [CharZero K] [CompleteSpace K]

include hφ in
/-- In the application Z is the integral norm of the full constant term.
For every coefficient of the inverse coordinate, the specialization of the
proper factor minus one is exactly zero. -/
theorem evaluated_factor_zero {c D : K} (hc : ‖c‖ < 1) (hD : D ≠ 0)
    {Z : R⟦X⟧⟦X⟧} (h₀ : constantCoeff Z = 1) (hZ : ∀ i, coeff (i+1) Z ∈ G.split.ambient)
    {z : ℕ → R⟦X⟧} {L : ℕ → K} (hz : ∀ i, z i ∈ G.split.ambient)
    (hl : ∀ i, PowerSeries.map φ (z i) =
      (D * c^i) • coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z)))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ n, ‖φ (coeff n (z i))‖ < ε)
    (hs : ∀ n, HasSum (fun i => φ (coeff n (z i))) (L n))
    (hd : Tendsto L atTop (𝓝 0)) (j : ℕ) :
    HasSum (fun i => c^i * φ (coeff j (G.test (coeff i (X * G.split.A Z))))) 0 := by
  obtain ⟨π,hπ⟩ := G.integral_extension φ
  have hm : ∀ a ∈ G.split.left, ∀ b ∈ G.split.left,
      π.toAddMonoidHom (PowerSeries.map φ (a*b)) =
      π.toAddMonoidHom (PowerSeries.map φ a) * π.toAddMonoidHom (PowerSeries.map φ b) := by
    intro a ha b hb
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [hπ _ (G.split.lmem (G.split.lmul ha hb)), hπ _ (G.split.lmem ha),
      hπ _ (G.split.lmem hb),G.test_mul ha hb,map_mul]
  have hb (b) (h : b ∈ G.split.right) : π (PowerSeries.map φ b) = 0 := by
    rw [hπ _ (G.split.rmem h), G.test_right h, map_zero]
  have hp (a) (h : a ∈ G.split.left) : constantCoeff (π (PowerSeries.map φ a)) = 0 := by
    rw [hπ _ (G.split.lmem h), ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, G.test_constant (G.split.lmem h), map_zero]
  have hi (a) (h : a ∈ G.split.left) (n) : ‖coeff n (π (PowerSeries.map φ a))‖ ≤ 1 := by
    rw [hπ _ (G.split.lmem h), coeff_map]
    exact hφ _
  have hv (k : ℕ) : HasSum (fun i : ℕ => c^i *
      coeff k (π (coeff i (logOf (PowerSeries.map (PowerSeries.map φ) Z))))) 0 := by
    have h := (G.ultra_test_zero φ hφ hz hu hs hd k).mul_left D⁻¹
    rw [mul_zero] at h
    refine h.congr_fun fun i => ?_
    rw [← coeff_map, ← hπ _ (hz i),hl, map_smul, map_smul, smul_eq_mul]
    field_simp
  have he := G.split.evaluated_factor (PowerSeries.map φ) π.toAddMonoidHom
    hm hc hb hp hi h₀ hZ hv
  have he' := he.sums j
  rw [map_zero] at he'
  refine he'.congr_fun fun i => ?_
  have hi' : coeff i (X * G.split.A Z) ∈ G.split.ambient := by
    cases i with
    | zero => simp
    | succ n => rw [coeff_succ_X_mul]; exact G.split.lmem (G.split.factors_mem hZ n).1
  simp only [Projection.Split.project,coeff_mk,LinearMap.toAddMonoidHom_coe]
  rw [hπ _ hi',coeff_map]

end Turns.Decay.PoleGroup
