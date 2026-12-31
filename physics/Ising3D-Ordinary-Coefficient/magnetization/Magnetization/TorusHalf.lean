import Magnetization.TorusWeights
import Magnetization.HalfPlane
import Magnetization.ConfigDerivative
import Ising.PaperII.MagneticField.Response.Response

/-!
# Angular comparison of the torus magnetization

The finite sum below uses exactly the LLQS activity polynomial and its
Euler derivative, at all complex activities. Averaging the single-site
bounds over all sites gives the comparison for its logarithmic derivative.
-/

open Ising3D Polynomial

noncomputable section
namespace Magnetization

theorem torus_config_Z (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    configZ (torusPair L K) t = (p2H_QC L K).eval t := by
  rw [configZ, p2H_QC_eval]
  simp only [cutWeight_torusPair, Complex.ofReal_pow]

theorem torus_config_D (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    configD (torusPair L K) t = t * (derivative (p2H_QC L K)).eval t := by
  rw [configD, p2H_QC_deriv_eval]
  simp only [cutWeight_torusPair, Complex.ofReal_pow]

theorem torus_config_M (L : ℕ) [NeZero L] (K : ℝ) (t : ℂ) :
    configM (torusPair L K) t = p2H_resp L K t := by
  rw [configM, torus_config_D, torus_config_Z, exAH_pt_card_site, Nat.cast_pow,
    div_mul_div_comm, ← mul_assoc, p2H_resp]

/-- Section 3, the common-field comparison on periodic cubic tori. -/
theorem torus_half_plane (K : ℝ) (hK : 0 ≤ K) (L : ℕ) [NeZero L] (_hL : 3 ≤ L)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (θ : ℝ) :
    p2H_prho L K ρ 0 ≤ p2H_prho L K ρ θ := by
  let t := (ρ : ℂ) * Complex.exp (θ * Complex.I)
  have ht : ‖t‖ = ρ := by
    unfold t
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hZ (w : ℂ) (hw : ‖w‖ < 1) : configZ (torusPair L K) w ≠ 0 := by
    rw [torus_config_Z]
    exact p2H_QC_ne_zero L K hK w hw
  have hr : ‖(ρ : ℂ)‖ < 1 := by simpa [abs_of_pos hρ] using hρ'
  have ht' : ‖t‖ < 1 := ht.trans_lt hρ'
  simp only [p2H_prho, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    ← torus_config_M]
  change (configM (torusPair L K) (ρ : ℂ)).re ≤ (configM (torusPair L K) t).re
  rw [configM_eq _ _ (hZ ρ hr), configM_eq _ _ (hZ t ht')]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ ↦ ?_) (by positivity)
  have h := config_half_all (s := Finset.univ) (z := fun _ ↦ t)
    (torusPair_bounds L K hK) (torusPair_symm L K)
    (fun _ _ ↦ ⟨hρ.trans_eq ht.symm, ht'⟩)
    (by rw [configSum_Z]; exact hZ t ht') (Finset.mem_univ o)
  simpa only [ht] using h

end Magnetization
