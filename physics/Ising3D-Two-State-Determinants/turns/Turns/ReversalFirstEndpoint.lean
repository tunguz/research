import Turns.ReversalFirstPrincipal
import Turns.ReversalFirstSigned
import Turns.ReversalFirstCoordRays

/-!
# First pole to the shared-eigenvector case

The all-order rooted identity provides the three equations used here.
The integer 980 enters in the eighth pole, from the alternating two-axis
words, and is a unit at three.
-/

noncomputable section
namespace Turns.ReversalFirst

open Matrix CyclicAlgebra

variable {F : Type*} [NormedField F] {x : Parameters F}

theorem extracted (x : Parameters F) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 8) :
    Extracted x k
      (if k = 8 then Leading.twoAxisForm x.γ else Leading.singleAxisForm k x.α x.κ) := by
  have h := Leading.TraceWord.sum_selected (signed x) k hk
  rw [← selectedSum_eq, signed_kappa] at h
  exact h

variable [IsUltrametricDist F]

theorem vanish (hx : x.Small) (h₃ : ‖(3:F)‖ < 1) (hp : ∀ k, HasSum (residue x k) 0) :
    x.α = 0 ∧ x.γ = 0 ∧ x.κ = 0 :=
  vanish_of_extraction hx h₃ hp (extracted x 1 (by decide))
    (extracted x 2 (by decide)) (extracted x 8 (by decide))

variable [CharZero F] {A B C : Walk.Mat F} {Q s : F}

/-- The common left eigenvector can be on either side before taking the
transpose. No separation assumption on the three turn blocks is needed. -/
theorem shared_of_expansion (h₃ : ‖(3:F)‖ < 1)
    (hs : ‖s‖ < 1) (hm : ScaledMatch A B C Q s) (hx : x.Small)
    (hK : A - C = !![1,0;0,x.δ])
    (hu : IsUnit (1 - U₀ (2 / (1 - x.δ)) * couple C B).det)
    (ht : transform (U₀ (2 / (1 - x.δ))) (couple C B) = x.block)
    (h : RootedExpansion x A B C) :
    Shared A B C ∨ Shared Aᵀ Bᵀ Cᵀ := by
  obtain ⟨ha,hg,hp⟩ := vanish hx h₃ (projected hx h hm hs)
  have hd : 1 - x.δ ≠ 0 := sub_ne_zero.mpr fun he =>
    (ne_of_lt hx.delta) (by rw [← he, norm_one])
  exact shared_of_product (J := !![x.α,x.u₁;x.u₂,x.u₃]) (L := !![x.γ,x.ξ;x.η,x.u₄])
    hK (div_mul_cancel₀ _ hd) hu ht ha hg hp

end Turns.ReversalFirst
