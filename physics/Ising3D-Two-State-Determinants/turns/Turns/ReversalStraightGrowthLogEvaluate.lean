import Turns.ReversalStraightGrowthSigned
import Turns.ReversalStraightGrowthBond

/-! # From a common finite window at each order to the signed equation -/

namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Poles Boundary Finset ProjectionMoments LaurentNorm
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]

noncomputable def jetSum (φ : K →+* Polynomial K) (u E c r : Polynomial K) (n N : ℕ) :=
  ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):Polynomial K) *
    active (Active.w (Polynomial K)) (Active.z (Polynomial K))
      (origin (2*n) (phaseHom φ u E c r m (leading K (logarithm K m N)))) m

theorem top_row {F : Exp → K[T;T⁻¹]} (r D c : K) {n N : ℕ} (hn : n ≠ 0) (hN : 2*n ≤ N)
    (hw : (∑ d ∈ top n, Polynomial.C (6 * high F n d / n) *
      ((Polynomial.C (D/2))^(d 0)*Polynomial.X^(d 1)*(Polynomial.C c)^(d 2)*
        ((Polynomial.C r)^2)^(d 5))) =
      jetSum Polynomial.C (Polynomial.C (D/2)) Polynomial.X
        (Polynomial.C c) (Polynomial.C r) n N) :
    (2*n : Polynomial K) * topLog F r D c n =
      coeff (2*n) (signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c)) := by
  have he : 2 * Polynomial.C (D/2) = Polynomial.C D := by
    rw [← map_ofNat Polynomial.C 2,← map_mul]
    congr 1
    ring
  have hs := phase_signed Polynomial.C (Polynomial.C (D/2)) Polynomial.X
    (Polynomial.C c) (Polynomial.C r) hn hN
  rw [he, Nat.cast_mul, Nat.cast_ofNat] at hs
  rw [← hs]
  congr 1
  refine Eq.trans ?_ hw
  rw [topLog]
  refine sum_congr rfl fun d _ => ?_
  simp only [mon,map_mul,map_pow]
  ring

end Turns.Reversal.Straight.Infinity.Jet
