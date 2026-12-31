import Turns.AxisCheck
import Turns.AxisUMinus18

namespace Turns.Axis.UMinus18

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem gen8 : Sparse.ev G8 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 8 18 G8 m8 d8 (by decide) (by decide)
    ⟨4, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen10 : Sparse.ev G10 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 10 18 G10 m10 d10 (by decide) (by decide)
    ⟨5, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen12 : Sparse.ev G12 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 12 18 G12 m12 d12 (by decide) (by decide)
    ⟨6, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen14 : Sparse.ev G14 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 14 18 G14 m14 d14 (by decide) (by decide)
    ⟨7, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen16 : Sparse.ev G16 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 16 18 G16 m16 d16 (by decide) (by decide)
    ⟨8, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen18 : Sparse.ev G18 ∈ Ideal.span (generators .uniform (-1) 18) := by
  exact checked_generator (-1) 18 18 G18 m18 d18 (by decide) (by decide)
    ⟨9, rfl⟩ (by decide +kernel) (by decide +kernel)

def rows : List (Sparse.Poly × Sparse.Poly) := [(G8, W8), (G10, W10), (G12, W12), (G14, W14), (G16, W16), (G18, W18)]

private theorem checkCombination : Sparse.zero (Sparse.difference rows 24 den) = true := by
  decide +kernel

theorem checked : Certificate .uniform (-1) 18 24 := by
  refine Sparse.certificate _ _ _ den rows (by decide +kernel) (Sparse.ev_zero _ checkCombination) ?_
  intro b hb
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact gen8
  · exact gen10
  · exact gen12
  · exact gen14
  · exact gen16
  · exact gen18

end Turns.Axis.UMinus18
