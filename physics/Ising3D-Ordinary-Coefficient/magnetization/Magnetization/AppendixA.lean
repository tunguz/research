import Magnetization.Bridge
import Magnetization.CurrentTests
import Magnetization.CurrentTorus
import Magnetization.FourierWeights
import Magnetization.RCMain

/-!
# Appendix A. Uniform response via currents and the Fourier Green function

All current quantities use the same couplings and the same torus as the
spin variance. The sequence of sides is 4, 6, 8, … . The radius is held
fixed while taking the thermodynamic limit at positive field.
-/

open Ising3D IsingGalois Filter Topology Finset
namespace Magnetization.AppendixA
open Magnetization.Fourier

/-- Use the factorial-current mass and covariance identities in the shell
construction. Both identities include the case of coincident marks. -/
theorem components : Components := by
  constructor
  · intro K h hK hh N
    obtain ⟨hn,hχ,hm⟩ := RC.torus_chi hK.le hh.le N
    refine ⟨?_, hχ.trans hm⟩
    rw [torusSusceptibility_eq_sum]
    exact sum_nonneg fun j _ => hn j
  intro K h hK hh N R hR
  have hE := RC.torus_oriented (show 3 ≤ 2 * (N+2) by omega)
  exact current_torus_of_decomposition hK.le hh.le hR
    (fun O => RC.long_cov _ hE hK.le hh.le O 0)
    (fun O => RC.long_mass _ hE hK.le hh.le O 0)

/-- The two radius terms with their dependence on the coupling. -/
theorem susceptibility_radius :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Set.Ioc (0 : ℝ) 1, 0 < couplingOf y →
      ∀ h : ℝ, 0 < h → ∀ R : ℕ, 0 < R →
        h * deriv (magnetization y) h ≤
          h * (1000 * (C / couplingOf y) * (R : ℝ)^2) +
          Real.sqrt (C / couplingOf y * (4 * (Real.log (Real.exp 1 * R) / R))) :=
  Fourier.radius components

theorem uniform_response : FieldEstimate := Fourier.response components

/-- Theorem A.1 in the paper's field variable, including the lower bound. -/
theorem response_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1,
      0 ≤ Magnetization.response h ∧ Magnetization.response h ≤
        C * (h^((1:ℝ)/5) * Real.log (Real.exp 1 / h)^((2:ℝ)/5)) := by
  obtain ⟨C, hC, hb⟩ := uniform_response
  refine ⟨C, hC, fun h hh => ⟨?_, hb h hh⟩⟩
  exact le_trans (div_nonneg hh.1.le (by norm_num))
    ((tanh_bounds hh.1 hh.2).1.trans (response_lower hh.1))

end Magnetization.AppendixA
