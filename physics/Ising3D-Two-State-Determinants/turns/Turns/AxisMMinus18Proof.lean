import Turns.AxisMixedCheck
import Turns.AxisMMinus18

namespace Turns.Axis.MMinus18

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem gen8_0 : Sparse.ev G8_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 8 0 18 G8_0 m8_0 d8_0 (by decide) (by decide)
    ⟨4, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen8_1 : Sparse.ev G8_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 8 1 18 G8_1 m8_1 d8_1 (by decide) (by decide)
    ⟨4, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen10_0 : Sparse.ev G10_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 10 0 18 G10_0 m10_0 d10_0 (by decide) (by decide)
    ⟨5, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen10_1 : Sparse.ev G10_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 10 1 18 G10_1 m10_1 d10_1 (by decide) (by decide)
    ⟨5, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen12_0 : Sparse.ev G12_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 12 0 18 G12_0 m12_0 d12_0 (by decide) (by decide)
    ⟨6, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen12_1 : Sparse.ev G12_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 12 1 18 G12_1 m12_1 d12_1 (by decide) (by decide)
    ⟨6, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen14_0 : Sparse.ev G14_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 14 0 18 G14_0 m14_0 d14_0 (by decide) (by decide)
    ⟨7, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen14_1 : Sparse.ev G14_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 14 1 18 G14_1 m14_1 d14_1 (by decide) (by decide)
    ⟨7, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen16_0 : Sparse.ev G16_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 16 0 18 G16_0 m16_0 d16_0 (by decide) (by decide)
    ⟨8, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen16_1 : Sparse.ev G16_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 16 1 18 G16_1 m16_1 d16_1 (by decide) (by decide)
    ⟨8, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen18_0 : Sparse.ev G18_0 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 18 0 18 G18_0 m18_0 d18_0 (by decide) (by decide)
    ⟨9, rfl⟩ (by decide +kernel) (by decide +kernel)

private theorem gen18_1 : Sparse.ev G18_1 ∈ mixedIdeal (-1) 18 := by
  exact checked_mixed (-1) 18 1 18 G18_1 m18_1 d18_1 (by decide) (by decide)
    ⟨9, rfl⟩ (by decide +kernel) (by decide +kernel)

def rows : List (Sparse.Poly × Sparse.Poly) := [
  (G8_0, W8_0),
  (G8_1, W8_1),
  (G10_0, W10_0),
  (G10_1, W10_1),
  (G12_0, W12_0),
  (G12_1, W12_1),
  (G14_0, W14_0),
  (G14_1, W14_1),
  (G16_0, W16_0),
  (G16_1, W16_1),
  (G18_0, W18_0),
  (G18_1, W18_1)]

private theorem checkCombination : Sparse.zero (mixedDifference rows 32 den) = true := by
  decide +kernel

theorem checked : MixedCert (-1) 18 32 := by
  refine mixed_certificate _ _ _ den rows (by decide +kernel) checkCombination ?_
  intro b hb
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gen8_0
  · exact gen8_1
  · exact gen10_0
  · exact gen10_1
  · exact gen12_0
  · exact gen12_1
  · exact gen14_0
  · exact gen14_1
  · exact gen16_0
  · exact gen16_1
  · exact gen18_0
  · exact gen18_1

end Turns.Axis.MMinus18
