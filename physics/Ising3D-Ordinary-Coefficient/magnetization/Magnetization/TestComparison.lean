import Ising.Shared.Foundations.Prelude

/-! # Positivity of measures from continuous tests -/

open MeasureTheory

namespace Magnetization

/-- Nonnegative continuous tests detect the order of finite Borel measures.
Outer regularity reduces to open sets, where Mathlib's continuous cutoff
formula expresses the measure as a supremum of test integrals. -/
theorem measure_le_of_continuous {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {ν μ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ f : X → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂ν) ≤ ∫ x, f x ∂μ) : ν ≤ μ := by
  refine Measure.le_iff'.2 fun s ↦ ?_
  rw [s.measure_eq_iInf_isOpen ν, s.measure_eq_iInf_isOpen μ]
  refine iInf_mono fun U ↦ iInf_mono fun _ ↦ iInf_mono fun hU ↦ ?_
  rw [hU.measure_eq_biSup_integral_continuous ν, hU.measure_eq_biSup_integral_continuous μ]
  exact iSup_mono fun f ↦ iSup_mono fun hf ↦ iSup_mono fun _ ↦
    iSup_mono fun h₀ ↦ iSup_mono fun _ ↦ ENNReal.ofReal_le_ofReal (h f hf h₀)

end Magnetization
