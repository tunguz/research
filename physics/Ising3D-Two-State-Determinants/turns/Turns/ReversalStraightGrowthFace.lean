import Turns.ReversalStraightGrowthRow
import Turns.ReversalStraightGrowthFinitePhase

/-! # Reading all leading entries from a common logarithm window -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset ProjectionMoments Boundary
open scoped LaurentPolynomial

variable {K A : Type*} [NormedField K] [CharZero K] [CommRing A]
    {f : Exp → K[T;T⁻¹]} {N n : ℕ}

theorem Represents.face (h : ∀ d ∈ top n, Represents d N (f d)) (hn : n ≠ 0)
    (φ : K →+* A) (p E c r : A) :
    (∑ d ∈ top n, φ (6 * high f n d / n) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):A) *
      active (Active.w A) (Active.z A)
        (origin (2*n) (phaseHom φ p E c r m (leading K (logarithm K m N)))) m := by
  refine Eq.trans ?_ (finite_numerator φ p E c r n N)
  refine sum_congr rfl fun d hd => ?_
  have he := (mem_top.mp hd).1
  rw [(h d hd).high_log he hn,he]

end Turns.Reversal.Straight.Infinity.Jet
