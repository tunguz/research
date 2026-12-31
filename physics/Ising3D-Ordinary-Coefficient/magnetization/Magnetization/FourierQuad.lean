import Magnetization.FourierFiniteInverse
import Magnetization.FourierQuadEnergy
import Magnetization.FourierQuadTilt
import Magnetization.FourierQuadVar

/-!
# Infrared bound with the inverse torus Laplacian

The Green potential realizes the nonconstant part of any real test
function as the divergence of a gradient. Gaussian domination therefore
bounds its exponential and second moments by the same Green form. The
constant part contributes the finite susceptibility divided by the volume.
-/

namespace Magnetization.Fourier

open Ising3D Finset

variable {L : ℕ} [NeZero L]

/-- The gradient of the Green potential has energy `bᵀ𝓛⁺b`, also when
the source has a nonzero constant part. -/
theorem green_energy (b : InfraSite L → ℝ) :
    infraEnergy (bondGrad (solve b)) = ∑ x, b x * solve b x := by
  rw [← lap_energy]
  simp only [lap_solve, mul_sub, sum_sub_distrib, ← sum_mul, sum_solve, zero_mul, sub_zero]
  exact sum_congr rfl fun x _ => mul_comm _ _

/-- The moment generating function estimate for any mean-zero real tilt. -/
theorem mgf (hL : 2 ∣ L) (h4 : 4 ≤ L) {K : ℝ} (hK : 0 < K) (h : ℝ)
    (b : InfraSite L → ℝ) (hb : ∑ x, b x = 0) :
    p2E_gibbs L K h (fun S => Real.exp (∑ x, b x * spin S x)) ≤
      Real.exp ((∑ x, b x * solve b x) / (2 * K)) := by
  have hm := flow_mgf L hL (by omega) hK h (bondGrad (solve b))
  simp only [div_bondGrad, lap_solve, hb, zero_div, sub_zero, green_energy] at hm
  simpa only [mul_comm] using hm

/-- Appendix A, equation (infrared), for every uniform field, every real
test function and every even torus of side at least four. -/
theorem infrared (hL : 2 ∣ L) (h4 : 4 ≤ L) {K : ℝ} (hK : 0 < K) (h : ℝ)
    (b : InfraSite L → ℝ) :
    spinVar K h b ≤ K⁻¹ * (∑ x, b x * solve b x) +
      deriv (p2E_mag L K) h / (L : ℝ)^3 * (∑ x, b x)^2 := by
  rw [spinVar_split]
  refine add_le_add_left ?_ _
  rw [le_inv_mul_iff₀ hK]
  have hs := field_flow_bound L hL (by omega) hK h (bondGrad (solve b))
  simpa only [div_bondGrad, lap_solve, green_energy] using hs

end Magnetization.Fourier
