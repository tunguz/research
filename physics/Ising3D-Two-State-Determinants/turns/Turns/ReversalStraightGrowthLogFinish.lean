import Turns.ReversalStraightGrowthLogEvaluate
import Turns.ReversalStraightGrowthFace
import Turns.ReversalStraightIdentities

/-! # Exposed signed identity from stable logarithm windows -/

namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries Boundary
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K] {F : Exp → K[T;T⁻¹]}

/-- The truncation order can be chosen separately for each bond order.
The finite top slice then uses the same truncation on all its rows. -/
theorem Stable.all_signs (h : Stable F) (h₀ : F 0 = 0) :
    ∀ r D c : K, 6 * bonds (D/2) c (r^2) (fun n d => 2*high F n d) =
      signed (Polynomial.C r) (Polynomial.C D) Polynomial.X (Polynomial.C c) := by
  apply Jet.signs F h₀
  intro r D c n hn
  obtain ⟨N,hN,hw⟩ := h.slice n
  exact top_row r D c hn.ne' hN (Represents.face hw hn.ne' Polynomial.C
    (Polynomial.C (D/2)) Polynomial.X (Polynomial.C c) (Polynomial.C r))

theorem Stable.signs (h : Stable (Straight.Taylor.F K)) : Straight.Taylor.Signs K :=
  h.all_signs (Straight.Taylor.F_zero K)

end Turns.Reversal.Straight.Infinity.Jet
