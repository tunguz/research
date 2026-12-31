import Magnetization.CertificateTangents
import Magnetization.StripMap

/-!
# From the seven horizontal bounds to complex growth

Rotate the strip so that the real part is the height in the paper.
The map `stripY` is even, so the upper half-strip already covers the disk.
-/

namespace Magnetization.Certificate.Tangents

open Real Complex.HadamardThreeLines

private lemma boundary_norm {X : ℂ} (hX : X.im = π/2) : ‖stripY X‖ = 1 := by
  have hexp : (Complex.exp X).re = 0 := by rw [Complex.exp_re, hX, cos_pi_div_two, mul_zero]
  have hden : Complex.exp X + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, hexp, Complex.one_re, Complex.zero_re] at h'
    norm_num at h'
  have hs : ‖Complex.exp X - 1‖ ^ 2 = ‖Complex.exp X + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_sub, Complex.normSq_add, hexp]
  rw [stripY, norm_pow, norm_div, div_pow, hs,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hden))]

private lemma rotate {z : ℂ} : (Complex.I * z).im = z.re := by
  simp

private noncomputable def rotated (P : Polynomial ℂ) (z : ℂ) :=
  P.eval (stripY (Complex.I * z))

private lemma rotated_reg (P : Polynomial ℂ) :
    DiffContOnCl ℂ (rotated P) (verticalStrip 0 (π/2)) := by
  apply DifferentiableOn.diffContOnCl
  have hc : closure (verticalStrip 0 (π/2)) ⊆ verticalClosedStrip 0 (π/2) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  intro z hz
  have hr : z.re ∈ Set.Icc (0 : ℝ) (π/2) := hc hz
  have hexp : 0 ≤ (Complex.exp (Complex.I * z)).re := by
    rw [Complex.exp_re, rotate]
    exact mul_nonneg (exp_pos _).le
      (cos_nonneg_of_mem_Icc ⟨(by linarith [hr.1, pi_pos]), hr.2⟩)
  have hden : Complex.exp (Complex.I * z) + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  have hd : DifferentiableAt ℂ Complex.exp (Complex.I * z) := Complex.differentiableAt_exp
  have he : DifferentiableAt ℂ stripY (Complex.I * z) :=
    ((hd.sub_const 1).div (hd.add_const 1) hden).pow 2
  exact (P.differentiableAt.comp z (he.comp z
    ((hasDerivAt_id' z).differentiableAt.const_mul Complex.I))).differentiableWithinAt

private lemma rotated_bdd (P : Polynomial ℂ) :
    BddAbove ((norm ∘ rotated P) '' verticalClosedStrip 0 (π/2)) := by
  have hb : BddAbove ((fun Y : ℂ => ‖P.eval Y‖) '' Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image P.continuous.norm).bddAbove
  apply hb.mono
  rintro _ ⟨z, hz, rfl⟩
  have hr : z.re ∈ Set.Icc (0 : ℝ) (π/2) := hz
  refine ⟨stripY (Complex.I * z), ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hr.2.eq_or_lt with h | h
  · exact (boundary_norm (rotate.trans h)).le
  · exact (stripY_norm_lt (by rw [rotate, abs_of_nonneg hr.1]; exact h)).le

private lemma covers {Y : ℂ} (hY : ‖Y‖ < 1) :
    ∃ z : ℂ, z.re ∈ Set.Ico (0:ℝ) (π/2) ∧ stripY (Complex.I * z) = Y := by
  obtain ⟨X, hX, hxy⟩ := stripY_cover hY
  obtain ⟨X, hx, he⟩ : ∃ X : ℂ, X.im ∈ Set.Ico (0 : ℝ) (π/2) ∧ stripY X = Y := by
    rcases le_total 0 X.im with h | h
    · exact ⟨X, ⟨h, (le_abs_self _).trans_lt hX⟩, hxy⟩
    · refine ⟨-X, ?_, ?_⟩
      · rw [Complex.neg_im, Set.mem_Ico]
        exact ⟨neg_nonneg.mpr h, (neg_le_abs _).trans_lt hX⟩
      · rw [← hxy, stripY_eq_tanh_sq, stripY_eq_tanh_sq, neg_div, Complex.tanh_neg, neg_sq]
  refine ⟨-Complex.I * X, ?_, ?_⟩
  · simpa using hx
  · rwa [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The seven finite-volume height bounds in Section 5 imply the uniform
complex estimate at every temperature in the disk. The polynomial can be
any activity frequency and `j` its positive index. -/
theorem disk_growth {P : Polynomial ℂ} {j : ℝ} (hj : 0 < j)
    (h0 : ∀ y ∈ Set.Ico (0:ℝ) 1, ‖P.eval (y:ℂ)‖ ≤ 1)
    (h1 : ∀ X : ℂ, X.im = 2 * arctan 0.20 → ‖P.eval (stripY X)‖ ≤ exp (j * 0.5525))
    (h2 : ∀ X : ℂ, X.im = 2 * arctan 0.35 → ‖P.eval (stripY X)‖ ≤ exp (j * 0.987))
    (h3 : ∀ X : ℂ, X.im = 2 * arctan 0.50 → ‖P.eval (stripY X)‖ ≤ exp (j * 1.457))
    (h4 : ∀ X : ℂ, X.im = 2 * arctan 0.65 → ‖P.eval (stripY X)‖ ≤ exp (j * 1.987))
    (h5 : ∀ X : ℂ, X.im = 2 * arctan 0.80 → ‖P.eval (stripY X)‖ ≤ exp (j * 2.610))
    (h6 : ∀ W : ℂ, ‖W‖ = 1 → ‖P.eval W‖ ≤ exp (j * 3.310))
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖P.eval Y‖ ≤ exp (0.99 * j * (2 * arcosh (√(‖1-Y‖ / (1-‖Y‖))))) := by
  have hline {x H : ℝ}
      (h : ∀ X : ℂ, X.im = x → ‖P.eval (stripY X)‖ ≤ exp (j * H)) (hp : 0 ≤ H) :
      profile (rotated P) j x ≤ H :=
    profile_le hj hp fun z hz => h _ (rotate.trans hz)
  have hzero : profile (rotated P) j 0 ≤ 0 := by
    apply hline _ le_rfl
    intro X hX
    obtain ⟨y, hy, he⟩ := stripY_real hX
    rw [he, mul_zero, exp_zero]
    exact h0 y hy
  have hend : profile (rotated P) j (π/2) ≤ 3.310 :=
    hline (fun _ hX => h6 _ (boundary_norm hX)) (by norm_num)
  obtain ⟨z, hz, rfl⟩ := covers hY
  have h := strip_bound (convex_profile hj (rotated_reg P) (rotated_bdd P)) hzero
    (hline h1 (by norm_num)) (hline h2 (by norm_num)) (hline h3 (by norm_num))
    (hline h4 (by norm_num)) (hline h5 (by norm_num)) hend hz
  have hr := stripY_ratio (X := Complex.I * z) (by rw [rotate, abs_of_nonneg hz.1]; exact hz.2)
  rw [hr, rotate]
  refine (norm_le_profile hj (rotated_bdd P) (z := z) ⟨hz.1, hz.2.le⟩).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (0.99 : ℝ) j, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hj.le

end Magnetization.Certificate.Tangents
