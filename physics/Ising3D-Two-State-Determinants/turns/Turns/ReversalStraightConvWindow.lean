import Turns.ReversalProjectionRows

/-!
# Reindexing the first-order window

The moment degree, explicit shift and residual ρ degree add up to r.
Choosing those degrees is equivalent to choosing two successive
antidiagonal indices, even when one of the three degrees is zero.
-/
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Pole.Explicit Finset

variable {R : Type*} [CommRing R]

theorem sum_window (r : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ window (1+0+r), if move i ≤ r then F i.1.2 i.2 (r - move i) else 0) =
      ∑ nu ∈ antidiagonal r, ∑ ab ∈ antidiagonal nu.1, F nu.2 ab.1 ab.2 := by
  rw [← sum_filter,sum_sigma']
  refine sum_bij' (fun i _ => ⟨(r-i.1.2,i.1.2),(i.2,r-move i)⟩)
    (fun j _ => ⟨(1+j.1.1,j.1.2),j.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨n,u⟩,a⟩ h
    rw [Finset.mem_filter,index_iff] at h
    simp only [move,mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    constructor <;> omega
  · rintro ⟨⟨v,u⟩,⟨a,b⟩⟩ h
    rw [Finset.mem_filter,index_iff]
    simp only [move,mem_sigma,HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  · rintro ⟨⟨n,u⟩,a⟩ h
    rw [Finset.mem_filter,index_iff] at h
    dsimp only [move] at h
    dsimp only
    rw [show 1+(r-u) = n by omega]
  · rintro ⟨⟨v,u⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma,HasAntidiagonal.mem_antidiagonal] at h
    dsimp only [move]
    rw [show r-u = v by omega, show r-(u+a) = b by omega]
  · intro i _
    rfl

end Turns.Reversal.Straight.First.Face.Linear
