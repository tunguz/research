import Turns.ReversalPolesMarkConstant
import Turns.ReversalPolesMarkDegreeLog

/-! # Joint stability in the logarithm, geometric and radial truncations -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Origin
open Window Finset
variable {K : Type*} [Field K] {k N n t : ℕ}

theorem radial_diff (h : N ≤ n) (hN : 0 < N) (ht : 3*n ≤ t)
    (hn : Low 3 ((datum K k t).determinant n))
    (hl : Low 3 ((datum K k t).determinant N)) (r : ℕ) :
    lift K k r (raw K k n t) - lift K k r (raw K k N t) ∈ high _ N := by
  rw [lift_correct ht hn,lift_correct (by omega : 3*N ≤ t) hl]
  have hs := logSum_stable (datum K k t) (logWeight K) _ h
    (reduced_mem _ (hN.trans_le h))
  have he := lift_high k r hs
  change contraction K k r (_-_) ∈ high _ N at he
  rw [map_sub] at he
  exact he

theorem all_radii (h : N ≤ n) (hN : 0 < N) (ht : 3*n ≤ t)
    (hn : Low 3 ((datum K k t).determinant n))
    (hl : Low 3 ((datum K k t).determinant N)) :
    (∑ r ∈ range n, lift K k r (raw K k n t)) -
    (∑ r ∈ range N, lift K k r (raw K k N t)) ∈ high _ N := by
  let F := fun r => lift K k r (raw K k n t)
  let G := fun r => lift K k r (raw K k N t)
  have ha : (∑ r ∈ range n, F r) - (∑ r ∈ range N, F r) ∈ high _ N := by
    rw [← sum_sdiff_eq_sub (range_mono h)]
    apply Ideal.sum_mem
    intro r hr
    exact active_high _ _ (le_of_not_gt fun hx => (mem_sdiff.mp hr).2 (mem_range.mpr hx))
  have hb : (∑ r ∈ range N, F r) - (∑ r ∈ range N, G r) ∈ high _ N := by
    rw [← sum_sub_distrib]
    exact Ideal.sum_mem _ fun r _ => radial_diff h hN ht hn hl r
  simpa only [sub_add_sub_cancel] using (high _ N).add_mem ha hb

theorem all_axes (h : N ≤ n) (hN : 0 < N) (ht : 3*n ≤ t)
    (hl : ∀ k l : ℕ, Low 3 ((datum K k t).determinant l)) :
    row K n t - row K N t ∈ high _ N := by
  rw [row,row,← sum_sub_distrib]
  exact Ideal.sum_mem _ fun k _ => all_radii h hN ht (hl k n) (hl k N)

end Turns.Reversal.Straight.Mark.Projection.Origin
