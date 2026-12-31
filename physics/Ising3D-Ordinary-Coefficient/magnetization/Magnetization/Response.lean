import Magnetization.ColdField
import Magnetization.HotField
import Magnetization.TorusField

/-!
# Uniform response to a positive field (Appendix A)

The susceptibility bound holds when `K ≥ 1/6` and on the full positive
field axis. At smaller coupling the path estimate is already linear in
the field. The same constant therefore works at every finite coupling.
-/

namespace Magnetization
open IsingGalois

/-- The short and long terms before the choice of the radius. -/
theorem susceptibility_radius {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hK : 0 < couplingOf y) (hh : 0 < h) (R : ℕ) (hR : 0 < R) :
    h * deriv (magnetization y) h ≤
      h * (1000 * (10000 / couplingOf y) * (R : ℝ)^2) +
      Real.sqrt (10000 / couplingOf y * (4 * (Real.log (Real.exp 1 * R) / R))) :=
  limiting_susceptibility_precise hK hh (tendsto_torusSusceptibility hy hh) R hR

theorem response_cold {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) (hK : 1 / 6 ≤ couplingOf y)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    magnetization y h - spontaneousMag y ≤ 120 * (1000 * 60000) * fieldRate h :=
  field_response (by norm_num : (0 : ℝ) ≤ 1000 * 60000)
    (zero_field_remainder y hy.1 hy.2).1
    (fun _ ht => magnetization_differentiableAt hy ht.1)
    (fun _ ht => limiting_susceptibility hK ht.1 (tendsto_torusSusceptibility hy ht.1)) hh

/-- The constants in the flow estimate, the cube sum and the derivative
comparison give an explicit, nonoptimal coefficient. -/
theorem response_upper_explicit {y h : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) :
    magnetization y h - spontaneousMag y ≤ 7200000000 * fieldRate h := by
  rcases le_total (couplingOf y) (1 / 6) with hK | hK
  · exact (hot_field_seven hy hK hh).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (hh.1.le.trans (field_le_fieldRate hh)))
  · simpa only [show (120 : ℝ) * (1000 * 60000) = 7200000000 by norm_num] using
      response_cold hy hK hh

/-- The constant is independent of the temperature parameter `y` and
the field `h`. In particular there is no exclusion at the transition. -/
theorem response_upper : ∃ A : ℝ, 0 < A ∧ ∀ y ∈ Set.Ioc (0 : ℝ) 1,
    ∀ h ∈ Set.Ioc (0 : ℝ) 1, magnetization y h - spontaneousMag y ≤ A * fieldRate h :=
  ⟨7200000000, by norm_num, fun _ hy _ hh => response_upper_explicit hy hh⟩

end Magnetization
