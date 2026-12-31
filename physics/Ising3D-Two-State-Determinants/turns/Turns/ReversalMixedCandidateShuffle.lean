import Turns.ReversalProjectionRows

/-!
# Regrouping deformation and moment degrees

Before combining degrees the explicit auxiliary exponent j is bounded by
the original parameter degree. The combined window is larger. Every extra
index has zero coefficient, so the two finite sums agree exactly.
-/
namespace Turns.ReversalMixed.CandidateFactors
open Finset Turns.Reversal.ProjectionMoments.Pole.Explicit

theorem shuffle {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → ℕ → ℕ → R)
    (hz : ∀ d n r j, n < j → f d n r j = 0) (N : ℕ) :
    (∑ i ∈ antidiagonal N, ∑ v ∈ window i.2, f i.1 v.1.1 v.1.2 v.2) =
      ∑ v ∈ window N, ∑ i ∈ antidiagonal v.1.1, f i.1 i.2 v.1.2 v.2 := by
  rw [sum_sigma', sum_sigma']
  let F : ((_ : ℕ × ℕ) × Idx) → ((_ : Idx) × (ℕ × ℕ)) :=
    fun ⟨(a,_),⟨(b,r),j⟩⟩ => ⟨⟨(a+b,r),j⟩,(a,b)⟩
  let G : ((_ : Idx) × (ℕ × ℕ)) → ((_ : ℕ × ℕ) × Idx) :=
    fun ⟨⟨(_,r),j⟩,(a,b)⟩ => ⟨(a,b+r),⟨(b,r),j⟩⟩
  refine sum_of_injOn F ?_ ?_ ?_ (fun _ _ => rfl)
  · have inv : Set.LeftInvOn G F ((antidiagonal N).sigma fun i => window i.2) := by
      rintro ⟨⟨a,d⟩,⟨⟨b,r⟩,j⟩⟩ h
      simp only [mem_coe, mem_sigma, index_iff] at h
      rw [← h.2.1]
    exact inv.injOn
  · rintro ⟨⟨a,d⟩,⟨⟨b,r⟩,j⟩⟩ h
    simp only [F, mem_coe, mem_sigma, HasAntidiagonal.mem_antidiagonal, index_iff] at h ⊢
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · rintro ⟨⟨⟨v,r⟩,j⟩,⟨a,b⟩⟩ h hn
    simp only [mem_sigma, index_iff, HasAntidiagonal.mem_antidiagonal] at h
    apply hz
    change b < j
    by_contra! hj
    refine hn ⟨⟨(a,b+r),⟨(b,r),j⟩⟩, ?_, ?_⟩
    · simp only [mem_coe, mem_sigma, HasAntidiagonal.mem_antidiagonal, index_iff]
      exact ⟨by omega, trivial, hj⟩
    · rw [← h.2]

end Turns.ReversalMixed.CandidateFactors
