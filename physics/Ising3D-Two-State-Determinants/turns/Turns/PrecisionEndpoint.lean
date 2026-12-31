import Turns.PrecisionDerivativeEndpoint
import Turns.PrecisionWordEval

/-!
# Elimination at a single unit straight pole

The Euler derivative of the trace is rooted before summation. Passing
to successively smaller ideal powers removes the resolvent remainder,
while an independent uniform estimate on the integral Laurent kernels
permits projection to any fixed principal coefficient. The vanishing
of the resulting leading coefficients forces the cross product to vanish.
-/

namespace Turns.Precision

open CycleSeries

variable {F : Type*} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
  {s δ a b u v c d κ : F}

theorem one_active_full
    (h₃ : ‖(3:F)‖ < 1) (hs : ‖s‖ < 1) (hδ : ‖δ‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hrev : a ^ 2 + c ^ 2 = 0)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n) :
    a = 0 ∧ b = 0 ∧ u * v = 0 ∧ c = 0 := by
  apply one_unit_endpoint hs h₃ hδ ha hb hu hv hc hd hrev hm
  exact fun x hx n r w => (wordCoeff_eq hx.delta n r w).symm

theorem one_active
    (h₃ : ‖(3:F)‖ < 1) (hs : ‖s‖ < 1) (hδ : ‖δ‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hrev : a ^ 2 + c ^ 2 = 0)
    (hm : ∀ n : ℕ, 0 < n → Walk.moment (rule δ a b u v c d) n =
      6 * κ * (Pressure.z n : F) * s ^ n) :
    u * v = 0 :=
  (one_active_full h₃ hs hδ ha hb hu hv hc hd hrev hm).2.2.1

end Turns.Precision
