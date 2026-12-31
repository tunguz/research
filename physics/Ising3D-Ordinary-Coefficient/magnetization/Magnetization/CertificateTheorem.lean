import Magnetization.CertificateSeries
import Magnetization.CertificateInnerFrequency
import Ising.PaperII.Results.Arithmetic.DivisibilityAndDegree

/-!
# Stabilization and the complex-temperature theorem of Sections 3 and 4

* `cubic_disk` proves the coefficient bound and zero-free disk for every
  nonempty finite subset of ℤ³ with plus exterior. The inner disk comes
  from the rooted percolation calculation in `CertificateClusters`. The
  outer circle uses vertex deletion in `CertificateOuterFrequency`.
* `comparison` proves the harmonic bound by maximum modulus on a half-annulus.
  The twenty intervals for `five_lines` are checked as real polynomial
  identities. `CertificateHadamard` combines the horizontal estimates and
  supporting lines to obtain the factor 0.99.
* `stabilization` combines the torus identity of Li, Li, Qi and Sun with
  convergence of the plus-cube average. Their Newton sum Gⱼ is the negative
  of uⱼ. The complex bound passes to the limit in `q_growth` and `G_growth`.
-/

namespace Magnetization.Certificate

open Ising3D Polynomial Filter Topology

/-- Lemma 3.1. One integral polynomial gives all sufficiently large torus
frequencies and the coefficientwise limit along plus cubes. -/
theorem stabilization {j : ℕ} (hj : 0 < j) :
    ∃ p : ℤ[X], p.natDegree ≤ 3 * j ∧
      p.map (Int.castRingHom ℚ) = -IsingGalois.G j ∧
      (∀ (L : ℕ) [NeZero L], 2 * j < L →
        -IsingGalois.newtonSum L j = p.map (Int.castRingHom ℚ)) ∧
      ∀ k : ℕ, Tendsto (fun L : ℕ ↦ (((plusPolynomial (lowT_cube L) j).coeff k : ℚ) : ℝ))
        atTop (𝓝 ((p.coeff k : ℤ) : ℝ)) := by
  refine ⟨-exAE_q j, ?_, ?_, ?_, plus_coefficient_limit hj⟩
  · rw [natDegree_neg]
    exact exAH_q_natDegree_le j
  · rw [Polynomial.map_neg, IsingGalois.ch_G_eq j hj]
  · intro L _ hL
    rw [Polynomial.map_neg, IsingGalois.ch_aux_newtonSum_eq j hj L hL]

theorem G_eval {j : ℕ} (hj : 0 < j) (Y : ℂ) :
    aeval Y (IsingGalois.G j) = (exAE_q j).eval₂ (Int.castRingHom ℂ) Y := by
  rw [IsingGalois.ch_G_eq j hj, aeval_def, eval₂_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]

/-- Complex growth of the stabilized coefficient at every order and
every complex temperature in the open unit disk. -/
theorem G_growth {j : ℕ} (hj : 0 < j) {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖aeval Y (IsingGalois.G j)‖ ≤ Real.exp (0.99 * j * diskGrowth Y) := by
  rw [G_eval hj]
  exact q_growth hj hY

/-- The magnetization series converges absolutely on the complex disk. -/
theorem summable_G {Y z : ℂ} (hY : ‖Y‖ < 1)
    (hz : ‖z‖ < Real.exp (-(0.99 * diskGrowth Y))) :
    Summable (fun j : ℕ ↦ aeval Y (IsingGalois.G (j+1)) * z^(j+1)) := by
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at hz
  refine ((summable_geometric_of_lt_one (by positivity) hz).mul_right
    (‖z‖ * Real.exp (0.99 * diskGrowth Y))).of_norm_bounded ?_
  intro j
  rw [norm_mul, norm_pow, ← pow_succ]
  refine (mul_le_mul_of_nonneg_right (G_growth (Nat.succ_pos j) hY)
    (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (‖z‖ ^ (j+1))]
  congr 2
  ring

/-- The average magnetization of plus cubes tends to the series with
the LLQS normalized Newton sums. -/
theorem plus_magnetization_limit {Y z : ℂ} (hY : ‖Y‖ < 1)
    (hz : ‖z‖ < Real.exp (-(0.99 * diskGrowth Y))) :
    Tendsto (fun L : ℕ ↦ 1 - 2 * eulerMean (lowT_cube L) Y z) atTop
      (𝓝 (1 + 2 * ∑' j : ℕ, aeval Y (IsingGalois.G (j+1)) * z^(j+1))) := by
  have h := ((cubic_series_limit hY hz).const_mul 2).const_sub 1
  simp only [neg_mul, tsum_neg, mul_neg, sub_neg_eq_add] at h
  simp_rw [G_eval (Nat.succ_pos _) Y]
  exact h

end Magnetization.Certificate
