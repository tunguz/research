import Turns.Sparse
import Turns.AxisCombine

/-! The two independent checks for each uniform sign use the same arithmetic.
The integer polynomial is compared directly to the grouped walk expression. -/

namespace Turns.Axis

theorem checked_generator (s : ℚ) (n N : ℕ) (g : Sparse.Poly) (m d : ℤ)
    (h₁ : 8 ≤ n) (h₂ : n ≤ N) (he : Even n) (hd : d ≠ 0)
    (h : Sparse.zero (Sparse.relation (uniformExpr s n) g m d) = true) :
    Sparse.ev g ∈ Ideal.span (generators .uniform s N) := by
  refine Sparse.member ?_ hd (Sparse.ev_zero _ h)
  apply Ideal.subset_span
  exact ⟨n,0,h₁,h₂,he,by decide,by simpa using eval_uniformExpr s n⟩

end Turns.Axis
