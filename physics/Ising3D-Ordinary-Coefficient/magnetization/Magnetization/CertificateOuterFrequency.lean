import Magnetization.CertificateOuterModel
import Magnetization.CertificateLogConverse

/-!
# The outer-circle bound for the actual activity coefficients

The finite graph version applies to every plus-boundary cube. It also
applies to every torus, in particular to the side 2j+1 used to define Gⱼ.
No thermodynamic limit is needed to pass to Gⱼ.
-/

noncomputable section
namespace Magnetization.Certificate.Outer

open Polynomial Real

/-- The coefficient bound for every graph of maximum degree six. -/
theorem logDeriv_outer {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ i, (nbr G Finset.univ i).card ≤ 6)
    {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖IsingGalois.logDerivCoeff (specialized G (w^2)) j‖ ≤
      (Fintype.card V : ℝ) * exp (j * L |w.im|) := by
  refine (logDerivCoeff_bound _ (specialized_coeff_zero G (w^2)) _
    (fun _ hz ↦ outer_zero_free G hdeg hw hz) hj).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (specialized_natDegree_le _ _)) (exp_pos _).le

/-- Evaluation of the normalized torus coefficient commutes with taking
the logarithmic derivative in the activity variable. -/
theorem newton_eval (ℓ : ℕ) [NeZero ℓ] (j : ℕ) (Y : ℂ) :
    aeval Y (IsingGalois.newtonSum ℓ j) =
      -((ℓ : ℂ)^3)⁻¹ * IsingGalois.logDerivCoeff (specialized (IsingGalois.torusGraph ℓ) Y) j := by
  rw [IsingGalois.newtonSum, map_neg, map_smul, Rat.smul_def, neg_mul, specialized_logDerivCoeff,
    IsingGalois.QV, aeval_def, eval₂_map, coe_eval₂RingHom]
  push_cast
  congr 3

/-- The outer estimate for any finite torus. -/
theorem newton_outer (ℓ : ℕ) [NeZero ℓ] {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖aeval (w^2) (IsingGalois.newtonSum ℓ j)‖ ≤ exp (j * L |w.im|) := by
  have h := logDeriv_outer (IsingGalois.torusGraph ℓ) (torus_nbr_le ℓ) hj hw
  have hcard : Fintype.card (IsingGalois.Torus ℓ) = ℓ^3 := by
    simp [IsingGalois.Torus, ZMod.card]
  rw [hcard, Nat.cast_pow] at h
  rw [newton_eval, norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos ℓ)) 3)]
  exact h

/-- The LLQS polynomial Gⱼ is minus the paper's uⱼ, with the same modulus. -/
theorem G_outer {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖aeval (w^2) (IsingGalois.G j)‖ ≤ exp (j * L |w.im|) :=
  newton_outer (2*j+1) hj hw

/-- The explicit harmonic majorant at every point of the unit circle. -/
theorem G_outer_U {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖aeval (w^2) (IsingGalois.G j)‖ ≤ exp (j * U |w.im|) := by
  have hs : |w.im| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, (Complex.abs_im_le_norm w).trans_eq hw⟩
  exact (G_outer hj hw).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (outer_comparison hs).1 (Nat.cast_nonneg _)))

/-- The top line of the strip estimate has a constant height. -/
theorem G_outer_endpoint {j : ℕ} (hj : 0 < j) {Y : ℂ} (hy : ‖Y‖ = 1) :
    ‖aeval Y (IsingGalois.G j)‖ ≤ exp (j * 3.310) := by
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq Y (show 0 < 2 by decide)
  rw [norm_pow] at hy
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hs : |w.im| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, (Complex.abs_im_le_norm w).trans_eq hw⟩
  have h := (outer_comparison hs).2
  exact (G_outer hj hw).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h.1.trans (h.2.le.trans (by norm_num))) (Nat.cast_nonneg _)))

end Magnetization.Certificate.Outer
