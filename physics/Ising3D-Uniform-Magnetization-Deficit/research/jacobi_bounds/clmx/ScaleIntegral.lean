import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Total mass of a limiting response deficit

Only right continuity at zero is needed for the improper integral.
Taking the supremum of the limiting pressure drops avoids interchanging
the large-volume and large-field limits.
-/

namespace Ising3D.Per
open Set Filter MeasureTheory
open scoped Topology

/-- A bounded primitive with positive derivative has integrable derivative
on the positive ray. The lower bound can be approached along any sequence
of fields, with no control of the derivative at zero. -/
theorem scale_integral {G g : ℝ → ℝ} {C L : ℝ}
    (hc : ContinuousOn G (Ici 0)) (hz : G 0 = 0)
    (hd : ∀ t, 0 < t → HasDerivAt G (g t) t)
    (_hg : ContinuousOn g (Ioi 0)) (hpos : ∀ t, 0 < t → 0 < g t)
    (hu : ∀ t, 0 ≤ t → G t ≤ C)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ L - ε ≤ G t) :
    IntegrableOn g (Ioi 0) ∧ L ≤ (∫ t in Ioi (0 : ℝ), g t) ∧
      (∫ t in Ioi (0 : ℝ), g t) ≤ C := by
  have hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => (hpos t ht).le
  have hm : MonotoneOn G (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _) hc
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).hasDerivWithinAt
    · rw [interior_Ici]
      exact hn
  let F := fun t : ℝ => G (max t 0)
  have hF : Monotone F := fun s t h =>
    hm (le_max_right s 0) (le_max_right t 0) (max_le_max h le_rfl)
  have hC : ∀ t, F t ≤ C := fun t => hu _ (le_max_right t 0)
  have hb : BddAbove (range F) := ⟨C, forall_mem_range.mpr hC⟩
  have hlim : Tendsto G atTop (𝓝 (⨆ t, F t)) := by
    refine (tendsto_atTop_ciSup hF hb).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrArg G (max_eq_left ht)
  have h0 := hc 0 (mem_Ici.mpr le_rfl)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg h0 hd hn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg h0 hd hn hlim, hz, sub_zero]
  refine ⟨le_of_forall_pos_le_add ?_, ciSup_le hC⟩
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := hl ε hε
  apply sub_le_iff_le_add.mp
  exact ht'.trans (by simpa only [F, max_eq_left ht] using le_ciSup hb t)

end Ising3D.Per
