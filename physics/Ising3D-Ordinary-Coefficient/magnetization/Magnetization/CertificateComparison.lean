import Magnetization.CertificateBoundary
import Magnetization.CertificateInnerArc
import Magnetization.CertificateMaximum
import Magnetization.CertificateU
import Magnetization.CertificateRest

/-!
# The harmonic comparison in the upper half-annulus

Weight the polynomial by the exponential of a holomorphic function whose
real part is the negative of the proposed bound. The ordinary maximum
modulus theorem then proves the comparison, even at zeros of the polynomial.
-/

noncomputable section
namespace Magnetization.Certificate

open Real Filter Set
open scoped Topology

/-- The diameter estimate and the estimates from inner and outer deletion. -/
structure Boundaries (P : Polynomial ℂ) (j : ℝ) : Prop where
  diameter : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖P.eval (y : ℂ)‖ ≤ 1
  inner : ∀ Y : ℂ, ‖Y‖ ≤ Inner.R → ‖P.eval Y‖ ≤ exp (j * Inner.F)
  outer : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval (w^2)‖ ≤ exp (j * Outer.L |w.im|)

def hol (w : ℂ) := holU w + holRest w

lemma hol_re {w : ℂ} (hw : w ∈ region) : (hol w).re = majorant w := by
  rw [hol, Complex.add_re, holU_re hw.2.1 hw.2.2, holRest_re hw.1 hw.2.2]
  unfold majorant
  dsimp only
  ring

def weighted (P : Polynomial ℂ) (j : ℝ) (w : ℂ) :=
  P.eval (w^2) * Complex.exp (-(j : ℂ) * hol w)

lemma weighted_diff (P : Polynomial ℂ) (j : ℝ) :
    DifferentiableOn ℂ (weighted P j) region := by
  intro w hw
  have dh : DifferentiableAt ℂ hol w :=
    (holU_diff hw.2.1 hw.2.2).add (holRest_diff hw.1 hw.2.2)
  exact ((P.differentiableAt.comp w ((hasDerivAt_id' w).differentiableAt.pow 2)).mul
    (dh.const_mul (-(j : ℂ))).cexp).differentiableWithinAt

lemma weighted_norm (P : Polynomial ℂ) (j : ℝ) {w : ℂ} (hw : w ∈ region) :
    ‖weighted P j w‖ = ‖P.eval (w^2)‖ / exp (j * majorant w) := by
  rw [weighted, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re,
    Complex.re_ofReal_mul, hol_re hw, exp_neg, div_eq_mul_inv]

variable {P : Polynomial ℂ} {j : ℝ}

/-- At the corners the nonnegative arctangent term may be dropped. At
nonreal boundary points use the continuous reciprocal form. -/
private lemma boundary_domination (hj : 0 < j) (h : Boundaries P j)
    {w : ℂ} (hw : w ∈ frontier region) :
    ∃ f : ℂ → ℝ, ContinuousAt f w ∧ (∀ z ∈ region, f z ≤ majorant z) ∧
      ‖P.eval (w^2)‖ ≤ exp (j * f w) := by
  obtain ⟨hr, hr', ha⟩ := region_closure (frontier_subset_closure hw)
  rcases ha.eq_or_lt with he | ha
  · refine ⟨base, base_continuous hr, fun _ hz ↦ base_le_majorant hz, ?_⟩
    rw [base_real hr' he.symm, mul_zero, exp_zero]
    have hw' : (w.re : ℂ) = w := Complex.ext rfl he
    have hs : w.re^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm w).trans hr')
    simpa only [Complex.ofReal_pow, hw'] using h.diameter (w.re^2) ⟨sq_nonneg _, hs⟩
  refine ⟨extended, extended_continuous hr ha, fun _ hz ↦ (extended_eq hz.1 hz.2.2).le, ?_⟩
  rcases hr.eq_or_lt with he | hr
  · rw [extended_inner he.symm]
    refine (h.inner _ (by rw [norm_pow, he])).trans (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (inner_majorant he.symm ha)) hj.le
  have hr₁ : ‖w‖ = 1 := hr'.eq_or_lt.resolve_right fun hlt ↦
    hw.2 (region_open.interior_eq.symm ▸ (show w ∈ region from ⟨hr, hlt, ha⟩))
  refine (h.outer w hr₁).trans (exp_le_exp.mpr ?_)
  rw [abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (extended_outer hr₁ ha) hj.le

private lemma boundary_eventually (hj : 0 < j) (h : Boundaries P j)
    (w : ℂ) (hw : w ∈ frontier region) (ε : ℝ) (hε : 1 < ε) :
    ∀ᶠ z in 𝓝[region] w, ‖weighted P j z‖ < ε := by
  obtain ⟨f, hc, hm, hbound⟩ := boundary_domination hj h hw
  have hd : ContinuousAt (fun z : ℂ ↦ ‖P.eval (z^2)‖ / exp (j * f z)) w := by
    have hp : ContinuousAt (fun z : ℂ ↦ P.eval (z^2)) w :=
      P.continuous.continuousAt.comp ((continuousAt_id' w).pow 2)
    exact hp.norm.div (continuousAt_const.mul hc).rexp (exp_pos _).ne'
  have hlt : ‖P.eval (w^2)‖ / exp (j * f w) < ε :=
    ((div_le_one (exp_pos _)).mpr hbound).trans_lt hε
  filter_upwards [self_mem_nhdsWithin, (hd.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hlt)] with z hz hz'
  rw [weighted_norm P j hz]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg _) (exp_pos _) ?_) hz'
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm z hz) hj.le)

/-- The harmonic majorant on the entire half-annulus. -/
theorem comparison (hj : 0 < j) (h : Boundaries P j)
    {w : ℂ} (hw : w ∈ region) : ‖P.eval (w^2)‖ ≤ exp (j * majorant w) := by
  have ht := max_of_boundary region_open region_bounded (weighted_diff P j)
    (boundary_eventually hj h) hw
  rwa [weighted_norm P j hw, div_le_one (exp_pos _)] at ht

end Magnetization.Certificate
