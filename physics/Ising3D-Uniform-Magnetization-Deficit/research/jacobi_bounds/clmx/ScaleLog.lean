import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic derivative on the real axis

Only the restriction of the generating function to the real axis enters
the pressure. In particular, zeros away from that axis cause no difficulty.
-/

namespace Ising3D.Per

/-- Scaled response associated to a limiting generating function. -/
noncomputable def scaleResponse (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (deriv f (t : ℂ)).re / (f t).re

/-- For an entire generating function real and at least one along the
real axis, its real log has the continuous derivative used for response. -/
theorem scale_log {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hp : ∀ t : ℝ, 1 ≤ (f t).re ∧ (f t).im = 0) :
    Continuous (scaleResponse f) ∧
    ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.log (f x).re) (scaleResponse f t) t := by
  have hn (t : ℝ) : (f t).re ≠ 0 := (lt_of_lt_of_le zero_lt_one (hp t).1).ne'
  refine ⟨?_, fun t => (hd (t : ℂ)).hasDerivAt.real_of_complex.log (hn t)⟩
  exact (Complex.continuous_re.comp (hd.deriv.continuous.comp Complex.continuous_ofReal)).div
    (Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)) hn

end Ising3D.Per
