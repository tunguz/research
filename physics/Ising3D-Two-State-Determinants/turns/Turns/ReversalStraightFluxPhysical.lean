import Turns.ReversalStraightFlux
import Turns.ReversalStraightTaylorPhys

/-!
# Uniform logarithm windows for the straight scale

The first identity fixes each physical coefficient, using a cutoff which
can depend on the thermal order. The adjusted comparison removes this
dependence. In particular a single explicit cutoff computes every
Taylor coefficient in a given parameter row.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Filter Finset PowerSeries

theorem stable_F (K : Type*) [NormedField K] [CharZero K] :
    Stable (Straight.Taylor.F K) :=
  (phys K).toStable

theorem stable_F_at (K : Type*) [NormedField K] [CharZero K] (d : Exp) (N : ℕ)
    (hN : 4 * (∑ j, d j) + 2 * d 5 + 1 ≤ N) (n : ℕ) :
    coeff n (Decay.expand (Straight.Taylor.F K d)) =
      (n:K)/6 * coeff (n + depth K d N) (Decay.expand (numerator K d N)) := by
  obtain ⟨L,hL,hNL⟩ := ((stable_F K d).and (eventually_ge_atTop N)).exists
  rw [hL n, coeff_numerator, coeff_numerator]
  exact congrArg ((n:K)/6 * ·) (sum_congr rfl fun m _ =>
    congrArg (((Nat.choose 3 m * 2^m : ℕ):K) * ·) (frontCoeff_stable m d n N L hN hNL).symm)

end Turns.Reversal.Straight.Infinity.Jet
