import Magnetization.CertificateComparison
import Magnetization.CertificateHadamard
import Magnetization.CertificateOuterFrequency

/-! # The complex-temperature estimate from the deletion bounds

The three boundary estimates suffice for every polynomial. Specializing
to the LLQS activity frequency removes the outer-circle hypothesis using
vertex deletion directly on its defining torus.
-/

noncomputable section
namespace Magnetization.Certificate

open Real

variable {P : Polynomial ℂ} {j : ℝ}

/-- The five horizontal estimates on the whole line, including points of
the inner disk. -/
lemma on_line (hj : 0 < j) (h : Boundaries P j)
    {b H : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hH : Inner.F ≤ H) (hline : LineBound b H)
    (X : ℂ) (hx : X.im = 2 * arctan b) :
    ‖P.eval (stripY X)‖ ≤ exp (j * H) := by
  obtain ⟨z, hz, hr, ha⟩ := horizontal_param hx
  have hu : ‖stripW X‖ < 1 := by
    have hv : |X.im| < π / 2 := by
      have hp := arctan_strictMono hb.2
      rw [arctan_one] at hp
      rw [hx, abs_of_nonneg (mul_nonneg (by norm_num) (arctan_nonneg.mpr hb.1.le))]
      linarith
    have ht : ‖stripW X ^ 2‖ < 1 := stripY_norm_lt hv
    rw [norm_pow] at ht
    nlinarith [norm_nonneg (stripW X)]
  change ‖P.eval (stripW X ^ 2)‖ ≤ _
  by_cases hd : ‖stripW X‖^2 ≤ Inner.R
  · exact (h.inner _ (by rwa [norm_pow])).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hj.le))
  have ha' : 0 < (stripW X).im := by
    rw [ha, imag]
    have hz' : z ≠ 0 := by
      intro hzero
      rw [radius, hzero] at hr
      nlinarith [norm_nonneg (stripW X)]
    have hbp := hb.1
    positivity
  have hw : stripW X ∈ region := ⟨not_le.mp hd, hu, ha'⟩
  apply (comparison hj h hw).trans
  rw [majorant_eq_horizontal hb.1.le hz.1 hr ha]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hline z hz (hr ▸ not_le.mp hd)).le hj.le)

theorem disk_growth (hj : 0 < j) (h : Boundaries P j)
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖P.eval Y‖ ≤ exp (0.99 * j * (2 * arcosh (√(‖1-Y‖ / (1-‖Y‖))))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := five_lines
  refine Tangents.disk_growth hj (fun _ hy ↦ h.diameter _ ⟨hy.1, hy.2.le⟩)
    (on_line hj h (by norm_num [Set.mem_Ioo]) (by norm_num [Inner.F]) h₁)
    (on_line hj h (by norm_num [Set.mem_Ioo]) (by norm_num [Inner.F]) h₂)
    (on_line hj h (by norm_num [Set.mem_Ioo]) (by norm_num [Inner.F]) h₃)
    (on_line hj h (by norm_num [Set.mem_Ioo]) (by norm_num [Inner.F]) h₄)
    (on_line hj h (by norm_num [Set.mem_Ioo]) (by norm_num [Inner.F]) h₅) ?_ hY
  intro W hW
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq W (show 0 < 2 by decide)
  rw [norm_pow] at hW
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hs : |w.im| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, (Complex.abs_im_le_norm w).trans_eq hw⟩
  have ht := (Outer.outer_comparison hs).2
  exact (h.outer w hw).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.1.trans (ht.2.le.trans (by norm_num))) hj.le))

/-- The activity estimate of Section 4, written with the LLQS sign
convention. The LLQS polynomial is the negative of the paper's uⱼ. -/
theorem G_disk_growth {n : ℕ} (hn : 0 < n)
    (hd : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖Polynomial.aeval (y : ℂ) (IsingGalois.G n)‖ ≤ 1)
    (hi : ∀ Y : ℂ, ‖Y‖ ≤ Inner.R →
      ‖Polynomial.aeval Y (IsingGalois.G n)‖ ≤ exp (n * Inner.F))
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖Polynomial.aeval Y (IsingGalois.G n)‖ ≤
      exp (0.99 * n * (2 * arcosh (√(‖1-Y‖ / (1-‖Y‖))))) := by
  let P := (IsingGalois.G n).map (algebraMap ℚ ℂ)
  have hp (W : ℂ) : P.eval W = Polynomial.aeval W (IsingGalois.G n) := by
    unfold P
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  rw [← hp]
  refine disk_growth (Nat.cast_pos.mpr hn) ⟨?_, ?_, ?_⟩ hY
  · intro y hy
    rw [hp]
    exact hd y hy
  · intro W hW
    rw [hp]
    exact hi W hW
  · intro w hw
    rw [hp]
    exact Outer.G_outer hn hw

end Magnetization.Certificate
