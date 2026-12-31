import Turns.SpinCertSharp
import Turns.SpinComputeLift

/-!
# Exact agreement range of the general spinor rule

The order-13 witness and degree-14 obstruction are independent. Together
they give the first failing order, including arbitrary scalar reversal and
multiplier. The same witness lower-bounds every common-action cutoff.
-/

namespace Turns.SpinCertSharp
open Walk

theorem fit_iff (N : ℕ) :
    (∃ a c b x y w μ : ℂ, Through N μ (rule (a • 1) (c • 1) (Spin.turn b x y w))) ↔ N < 14 := by
  constructor
  · rintro ⟨a,c,b,x,y,w,μ,h⟩
    by_contra! hN
    exact no_rule a c b x y w μ (fun k hk hu => h k hk (hu.trans hN))
  · intro hN
    obtain ⟨a,m,n,d,μ,h,_⟩ := SpinCompute.exists_fit13
    refine ⟨a,0,m+d,n,n,d-m,μ,?_⟩
    rw [zero_smul, Spin.rule_eq_block]
    exact fun k hk hu => h k hk (by omega)

theorem lower_bound {N : ℕ}
    (h : ∀ (μ : ℂ) (T : Blocks ℂ), Cube.CommonAction T → ¬ Through N μ T) : 14 ≤ N := by
  by_contra! hN
  obtain ⟨a,c,b,x,y,w,μ,hf⟩ := (fit_iff N).mpr hN
  have hn : Cube.NormalRule (rule (a • 1) (c • 1) (Spin.turn b x y w)) :=
    Or.inl ⟨a,c,b,x,y,w,rfl⟩
  exact h μ _ hn.common hf

end Turns.SpinCertSharp
