import Turns.ReversalPolesOldCommon

/-!
# Reindexing the finite window of the projected logarithm

For a fixed jet monomial the additional moment degrees determine the
six-variable exponent uniquely. Every coordinate of the three moments
is bounded by the resulting radial exponent. We may therefore enlarge
each inner window to a common finite box before exchanging the sums.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset

theorem window_index (u : Index) (a : Extra) : a ∈ window (Jet.index u a) := by
  rw [window,mem_Iic]
  intro j
  change a j ≤ u 5 + ∑ i, a i
  exact (single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) (mem_univ j)).trans
    (Nat.le_add_left _ _)

theorem sum_window {R : Type*} [AddCommMonoid R] (n : ℕ) (b d' : Exp) (u : Index)
    (f : Extra → R) (hd : n+b 5+b 3+b 4 ≤ d' 5)
    (hs : ∀ a, f a ≠ 0 → Jet.index u a ∈ Substitute.bound n b) :
    (∑ d ∈ Substitute.bound n b, ∑ a ∈ window d,
      if Jet.index u a = d then f a else 0) = ∑ a ∈ window d', f a := by
  calc
    _ = ∑ d ∈ Substitute.bound n b, ∑ a ∈ window d',
        if Jet.index u a = d then f a else 0 := by
      refine sum_congr rfl ?_
      intro d h
      rw [Substitute.bound,mem_Iic] at h
      refine sum_subset ?_ ?_
      · intro a ha
        rw [window,mem_Iic] at ha ⊢
        exact fun j => (ha j).trans ((h 5).trans hd)
      · intro a _ ha
        exact ite_eq_right (fun he : Jet.index u a = d => ha (he ▸ window_index u a))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro a _
      rw [sum_ite_eq]
      by_cases h : f a = 0
      · simp [h]
      · exact ite_eq_left (hs a h)

theorem lane_index {K : Type*} [NormedField K] [CharZero K] (m n : ℕ) (b d' : Exp)
    (u : Index) (F : Graded (Phase K)) (hd : n+b 5+b 3+b 4 ≤ d' 5)
    (hs : ∀ a : Extra, lane K m u a b n F ≠ 0 → Jet.index u a ∈ Substitute.bound n b) :
    (∑ d ∈ Substitute.bound n b, ∑ a ∈ window d,
      if Jet.index u a = d then lane K m u a b n F else 0) =
    ∑ a ∈ window d', lane K m u a b n F :=
  sum_window n b d' u (fun a => lane K m u a b n F) hd hs

end Turns.Reversal.Straight.Flux
