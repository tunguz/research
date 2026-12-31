import Turns.ReversalProjectionRows

/-! # Extracting auxiliary coefficients through the phase projection

The three phase kernels have coefficients in the ground ring. Extracting
the three auxiliary degrees therefore commutes with each multiplication
by such a kernel. The finite support may shrink on extraction.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face.Linear
open PowerSeries ProjectionMoments ProjectionMoments.Pole
open Turns.Projection.Mixed Turns.Projection.Jet

variable {R : Type*} [CommRing R]

private theorem slice_channel (m : ℕ) (i : Fin 3) (j : ℤ) (d : ℕ)
    (f : R⟦X⟧⟦X⟧) :
    slice d (f * channel R⟦X⟧ m i j) = slice d f * channel R m i j := by
  rw [← map_channel (C : R →+* R⟦X⟧) m i j, sm, slice_mul]

theorem test_coeff (F : Phases (Explicit.A (R⟦X⟧⟦X⟧))) (P : Phases (R⟦X⟧))
    (m u a r : ℕ) (h : ∀ (e : Exponents) (s : ℕ),
        coeff s (P.coeff e) = coeff r (coeff 1 (coeff a (coeff s (F.coeff e))))) :
    test R m u P = coeff r (coeff 1 (coeff a (test _ m u F))) := by
  have hs : P.coeff.support ⊆ F.coeff.support := by
    intro e he
    by_contra hn
    apply Finsupp.mem_support_iff.mp he
    ext1 s
    rw [h, Finsupp.notMem_support_iff.mp hn]
    simp
  have hp (e : Exponents) :
      P.coeff e = slice r (slice 1 (slice a (F.coeff e))) := by
    ext1 s
    rw [h, slice_coeff, slice_coeff, slice_coeff]
  change coeff u (project P (channel _ m 0) (channel _ m 1) (channel _ m 2)) =
    coeff r (coeff 1 (coeff a (coeff u
      (project F (channel _ m 0) (channel _ m 1) (channel _ m 2)))))
  rw [← slice_coeff a u, ← slice_coeff 1 u, ← slice_coeff r u]
  congr 1
  unfold project Finsupp.sum slice
  simp only [map_sum]
  refine (Finset.sum_subset hs (fun e _ he => ?_)).trans ?_
  · rw [Finsupp.notMem_support_iff.mp he, zero_mul, zero_mul, zero_mul]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [hp]
  change _ = slice r (slice 1 (slice a (_ * _ * _ * _)))
  simp only [slice_channel]

end Turns.Reversal.Straight.First.Face.Linear
