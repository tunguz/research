import Turns.ReversalPolesSpatialBase
import Turns.ReversalPolesSpatialAxis

/-! # The length-square variable in the localized step ring

The inclusion remains injective over any coefficient ring. Multiplication
by the step variable shifts the coefficients even in the presence of
zero divisors in the coefficient ring.
-/
noncomputable section
namespace Turns.Reversal.Spatial
open PowerSeries

variable (K : Type*) [CommRing K]

def f : K⟦X⟧ →+* L K := (inc K).comp (PowerSeries.expand 2 (by decide)).toRingHom

theorem f_injective : Function.Injective (f K) := by
  intro g h he
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers (X : K⟦X⟧)) (L K)).mp
      (show inc K (expand 2 (by decide) g) = inc K (expand 2 (by decide) h) from he)
  change X^n * expand 2 (by decide) g = X^n * expand 2 (by decide) h at hn
  ext1 j
  have hj := congrArg (coeff (2*j+n)) hn
  simpa only [coeff_X_pow_mul', ite_eq_left (show n ≤ 2*j+n by omega), Nat.add_sub_cancel,
    coeff_expand_mul] using hj

theorem f_X : f K X = (inc K X)^2 := by
  change inc K (expand 2 (by decide) X) = _
  rw [expand_X, map_pow]

theorem f_C (a : K) : f K (C a) = inc K (C a) := by
  change inc K (expand 2 (by decide) (C a)) = _
  rw [expand_C]

theorem f_inv : f K X * (inv K)^2 = 1 := by
  rw [f_X, ← mul_pow, X_inv, one_pow]

end Turns.Reversal.Spatial
