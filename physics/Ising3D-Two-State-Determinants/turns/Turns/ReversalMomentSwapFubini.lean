import Turns.ReversalMomentBound
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Interchanging a geometric tail with a marker sum

Every fixed auxiliary order h has a convergent marker sum. A geometric
majorant in h, uniform in the marker index, then makes the whole family
summable in an ultrametric field. No uniform convergence in the reverse
direction or assumed bound on the ramification index is needed.
-/

noncomputable section
namespace Turns.ReversalMoment.Analytic

open Finset Filter Topology

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {μ : ℝ} {f : ℕ → ℕ → K} {g : ℕ → K}

theorem geometric_summable (hμ : 0 ≤ μ) (hμ' : μ < 1)
    (hf : ∀ m h, ‖f m h‖ ≤ μ^h) (hg : ∀ h, HasSum (fun m => f m h) (g h)) :
    Summable (Function.uncurry f) := by
  apply (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero _).mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε hμ'
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ h ∈ range N, ‖f m h‖ < ε := by
    refine (eventually_all_finset _).mpr fun h _ => ?_
    have ht := (hg h).summable.tendsto_atTop_zero
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  filter_upwards [((range M) ×ˢ (range N)).eventually_cofinite_notMem] with p hp
  rcases p with ⟨m,h⟩
  rw [dist_zero_right,Function.uncurry_apply_pair]
  rcases le_or_gt N h with hh|hh
  · exact (hf m h).trans_lt ((pow_le_pow_of_le_one hμ hμ'.le hh).trans_lt hN)
  · have hm : M ≤ m := by
      by_contra! hm
      exact hp (mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hh⟩)
    exact hM _ hm _ (mem_range.mpr hh)

theorem geometric_interchange (hμ : 0 ≤ μ) (hμ' : μ < 1)
    (hf : ∀ m h, ‖f m h‖ ≤ μ^h) (hg : ∀ h, HasSum (fun m => f m h) (g h)) :
    (∑' m, ∑' h, f m h) = ∑' h, g h := by
  rw [← (geometric_summable hμ hμ' hf hg).tsum_comm]
  exact tsum_congr fun h => (hg h).tsum_eq

end Turns.ReversalMoment.Analytic
