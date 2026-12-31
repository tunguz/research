import Turns.Results
import Turns.SpinCompute
import Turns.SpinCertSharpProof

/-!
# Excluding all spinor turns over the complex numbers

The cancellation certificate applies directly to the normalized trace
polynomials in the four reduced parameters. We compare with the original
cubic pressure, including its quadratic coefficient. No numerical rank or
trace hypotheses are needed.
-/

namespace Turns.SpinCertSharp
open Walk

theorem no_reduced (a m n d μ : ℂ) :
    ¬ Through 14 μ (Spin.reduced a m n d) :=
  certificate14.no_through (SpinCompute.atSpin a m n d) _ μ (fun k hk he hu =>
    SpinCompute.row_correct a m n d k hk he (by omega))

/-- The full spinor family in any common internal basis. -/
theorem no_form {A C : Mat ℂ} {B : Blocks ℂ} (hf : Cube.SpinForm A C B) (μ : ℂ) :
    ¬ Through 14 μ (rule A C B) := by
  intro h
  obtain ⟨a,m,n,d,hm⟩ := hf.reduction_through h (by decide)
  exact no_reduced a m n d μ hm

theorem no_rule (a c b x y w μ : ℂ) :
    ¬ Through 14 μ (rule (a • 1) (c • 1) (Spin.turn b x y w)) := by
  refine no_form ⟨1,a,c,b,x,y,w,rfl,rfl,?_⟩ μ
  intro u v _
  simp [Centralizer.inBasis]

theorem no_spin_case (μ : ℂ) : ¬ SpinCase μ := by
  rintro ⟨a,m,n,d,_,h⟩
  exact no_reduced a m n d μ ((through_iff _ _ _).mpr
    (fun k _ => congrArg (PowerSeries.coeff k) h))

end Turns.SpinCertSharp
