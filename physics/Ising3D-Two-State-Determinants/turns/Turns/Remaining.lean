import Turns.Frontier
import Turns.SpinCertSharpFit

/-! # Eliminating the spinor alternative from the common-action theorem -/
noncomputable section
namespace Turns
open Walk

theorem common_two_iff (μ : ℂ) :
    (∃ T : Blocks ℂ, (∃ P : Ray → (Mat ℂ)ˣ, Cube.CommonAction (gauge P T)) ∧
      IsingIdentity μ T) ↔ Uniform μ ∨ CyclicCase μ := by
  rw [common_iff, or_iff_right (SpinCertSharp.no_spin_case μ)]

/-- A single cutoff for all gauges and complex multipliers is equivalent
to the two remaining all-orders exclusions over number fields. -/
theorem common_finite_two_iff :
    CommonFinite ↔ ∀ q : ℚ, q ≠ 0 → ¬ UniformOver q ∧ ¬ CyclicOver q := by
  rw [common_finite_iff]
  exact ⟨fun h q hq => ⟨(h q hq).1, (h q hq).2.2⟩,
    fun h q hq => ⟨(h q hq).1, SpinCertSharp.no_spin_case _, (h q hq).2⟩⟩

theorem CommonFinite.excludes (h : CommonFinite) (μ : ℂ) (T : Blocks ℂ)
    (P : Ray → (Mat ℂ)ˣ) (hP : Cube.CommonAction (gauge P T)) :
    ¬ IsingIdentity μ T := by
  obtain ⟨N, hn⟩ := h
  intro hi
  exact hn μ T P hP ((through_iff _ _ _).mpr (fun k _ => congrArg (PowerSeries.coeff k) hi))

end Turns
