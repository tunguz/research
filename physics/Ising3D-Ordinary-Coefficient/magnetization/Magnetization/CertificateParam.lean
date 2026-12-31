import Magnetization.Certificate

/-!
# Strip parameter of the harmonic majorant

The real coordinate z is obtained directly from the exponential formula for
the Cayley transform. This avoids selecting any inverse trigonometric branch.
-/

noncomputable section

namespace Magnetization.Certificate

open Real

/-- Complex coordinate before the squaring that gives the temperature. -/
def stripW (X : ℂ) := (Complex.exp X - 1) / (Complex.exp X + 1)

private lemma angle_cos (b : ℝ) : cos (2 * arctan b) = (1-b^2)/(1+b^2) := by
  rw [cos_two_mul, cos_arctan, div_pow, sq_sqrt (by positivity)]
  field_simp
  ring

private lemma angle_sin (b : ℝ) : sin (2 * arctan b) = 2*b/(1+b^2) := by
  rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, ← sq,
    sq_sqrt (by positivity)]
  ring

theorem horizontal_param {b : ℝ} {X : ℂ} (hX : X.im = 2 * arctan b) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, ‖stripW X‖^2 = radius b z ∧ (stripW X).im = imag b z := by
  let d := (exp X.re + 1)^2 + b^2*(exp X.re - 1)^2
  have he := exp_pos X.re
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < 1 + b^2 := by positivity
  have hn : Complex.normSq (Complex.exp X + 1) = d/(1+b^2) := by
    rw [Complex.normSq_add, map_one, map_one, mul_one, Complex.normSq_eq_norm_sq, Complex.norm_exp,
      Complex.exp_re, hX, angle_cos]
    unfold d
    field_simp
    ring
  let z := √(4 * exp X.re / d)
  have hz : z^2 = 4 * exp X.re / d := sq_sqrt (by positivity)
  refine ⟨z, ⟨sqrt_nonneg _, ?_⟩, ?_, ?_⟩
  · apply sqrt_le_one.mpr
    rw [div_le_iff₀ hd]
    unfold d
    nlinarith only [sq_nonneg (exp X.re - 1), sq_nonneg (b*(exp X.re-1))]
  · rw [stripW, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      hn, Complex.normSq_sub, map_one, map_one, mul_one, Complex.normSq_eq_norm_sq, Complex.norm_exp,
      Complex.exp_re, hX, angle_cos, radius, hz]
    field_simp
    unfold d
    ring
  · rw [stripW, Complex.div_im, hn, Complex.add_im, Complex.sub_im, Complex.add_re,
      Complex.sub_re, Complex.one_re, Complex.one_im, Complex.exp_im, hX, angle_sin, imag, hz]
    field_simp
    ring

/-- The positive solution of `t * (1 - r + t) = a²` in the closed upper
half-disk. -/
def angleVar (r a : ℝ) := (√((1-r)^2 + 4*a^2) - (1-r)) / 2

/-- The expression of the harmonic majorant using only |w|² and Im w. -/
def majorant (w : ℂ) : ℝ :=
  let r := ‖w‖^2
  let a := w.im
  let t := angleVar r a
  (21/5) * arsinh (√t) - (11/40)*(2*(1-r+t)-1)*√t*√(1+t) -
    a * (11/100 + (15/4)*g 1 r + (67/80)*g 3 r*(3*r-4*a^2)) +
    2 * Inner.F / π * arctan (2 * √Inner.R * a / (r - Inner.R))

lemma majorant_eq_horizontal {b z : ℝ} {w : ℂ} (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hr : ‖w‖^2 = radius b z) (ha : w.im = imag b z) :
    majorant w = horizontal b z := by
  have ht : angleVar (radius b z) (imag b z) = (b*z)^2 := by
    unfold angleVar radius imag
    rw [show (1 - (1 - (1-b^2)*z^2))^2 + 4*(b*z^2)^2 = ((1+b^2)*z^2)^2 by ring,
      sqrt_sq (by positivity)]
    ring
  have hv : 1 - radius b z + (b*z)^2 = z^2 := by unfold radius; ring
  unfold majorant horizontal correction
  dsimp only
  rw [hr, ha, ht, hv, sqrt_sq (by positivity)]

end Magnetization.Certificate
