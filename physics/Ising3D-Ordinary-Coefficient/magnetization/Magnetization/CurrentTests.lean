import Magnetization.RCIdentification
import Magnetization.Fourier

/-! # Current events tested against the torus Green function

The probability is taken in the union of two independent vacuum currents,
one on the full graph and one on the graph with the marked set deleted.
The variance and its constant Fourier mode use the original spin law.
-/

namespace Magnetization.RC
open Ising3D Finset Magnetization.Fourier

/-- Equation (test) for the current event of Appendix A. The proof also
allows signed weights, provided their sum is one. -/
theorem torus_test {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (N : ℕ) (T : Finset (InfraSite (side N))) (b : InfraSite (side N) → ℝ)
    (hb : ∀ i, i ∉ T → b i = 0) (hb1 : ∑ i, b i = 1) :
    torusMag K N h * RC.D (torusEdges (side N)) K h univ T ≤
      Real.sqrt (spinVar K h b) := by
  rw [D_eq_miss _ (torus_oriented (by unfold side; omega)) hK hh]
  exact torus_variance_test hK hh N T b hb hb1

/-- The two Appendix A tests combined before the volume limit. -/
theorem torus_test_green {K h : ℝ} (hK : 0 < K) (hh : 0 ≤ h)
    (N : ℕ) (T : Finset (InfraSite (side N))) (b : InfraSite (side N) → ℝ)
    (hb : ∀ i, i ∉ T → b i = 0) (hb1 : ∑ i, b i = 1) :
    torusMag K N h * RC.D (torusEdges (side N)) K h univ T ≤
      Real.sqrt (K⁻¹ * (∑ x, b x * solve b x) +
        deriv (torusMag K N) h / (side N : ℝ)^3) := by
  refine (torus_test hK.le hh N T b hb hb1).trans (Real.sqrt_le_sqrt ?_)
  have hf := quadratic hK h N b
  rw [hb1, one_pow, mul_one] at hf
  rw [torusMag_eq]
  exact hf

end Magnetization.RC
