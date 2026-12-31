import Turns.ReversalStraightConvBase

/-!
# Grouping the convolution by the two degrees

On the exposed face, the auxiliary degree of each summand is zero.
Grouping by the two remaining degrees identifies each finite fiber
with the corresponding coefficient of the row convolution.
-/

namespace Turns.Reversal.Straight.Infinity
open Finset

private theorem pair_fiber {n : ℕ} {d : Exp} (hd : d ∈ top n) (i j : ℕ) :
    (expPairs d).filter (fun ab => (main ab.1, main ab.2) = (i,j)) =
      ((top i) ×ˢ (top j)).filter (fun ab => d = ab.1+ab.2) := by
  ext ⟨a,b⟩
  simp only [mem_filter, mem_expPairs, mem_product, mem_top, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,h₁,h₂⟩
    have h := (mem_top.mp hd).2
    simp only [aux, Pi.add_apply] at h
    exact ⟨⟨⟨h₁,by unfold aux; omega⟩,⟨h₂,by unfold aux; omega⟩⟩,rfl⟩
  · rintro ⟨⟨⟨h₁,_⟩,⟨h₂,_⟩⟩,h⟩
    exact ⟨h,h₁,h₂⟩

theorem pair_conv {A : Type*} [CommRing A] (G F : Rows A) {n : ℕ} {d : Exp}
    (hd : d ∈ top n) :
    (∑ ab ∈ expPairs d, G (main ab.1) ab.1 * F (main ab.2) ab.2) =
      ∑ ij ∈ antidiagonal n, conv G F ij.1 ij.2 d := by
  have hmap : ∀ ab ∈ expPairs d, (main ab.1, main ab.2) ∈ antidiagonal n := by
    intro ab hab
    have h := (mem_top.mp hd).1
    rw [mem_expPairs.mp hab] at h
    apply HasAntidiagonal.mem_antidiagonal.mpr
    simp only [main, Pi.add_apply] at h ⊢
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun ab => (main ab.1, main ab.2)) hmap]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  rw [pair_fiber hd, sum_filter, sum_product, conv]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [(mem_top.mp ha).1, (mem_top.mp hb).1]

end Turns.Reversal.Straight.Infinity
