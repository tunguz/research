import RVBase
import NonzeroQFT.SelectionContactBump
import NonzeroQFT.SelectionTranslateSupport
import NonzeroQFT.ContactWickRadius
import NonzeroQFT.BalancedSusceptibility

/-! A fixed smooth source with a buffer of width L around a compact observation. -/

namespace Ising3D

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open ConstructiveQFT.OsterwalderSchraderAxiom

/-- For each mesh the probe and all its buffer boxes lie in every sufficiently
large free volume. The same continuum source is valid at all meshes. -/
theorem rv_window (f : RealTest) (hf : HasCompactSupport (⇑f)) (L : ℕ) :
    ∃ q : RealTest, HasCompactSupport (⇑q) ∧ ∀ n : ℕ, 0 < n →
      ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), f (latticePoint (n : ℝ)⁻¹ x.val) ≠ 0 →
        (∀ y : Site, latticeRadius (y - x.val) ≤ L*n → y ∈ box N) ∧
        (∀ y : ↥(box N), latticeRadius (y.val - x.val) < L*n →
          q (latticePoint (n : ℝ)⁻¹ y.val) = 1) := by
  obtain ⟨K, _, hk⟩ := exists_support_radius hf
  obtain ⟨q, hq, _, hone⟩ := exists_susceptibility_test (L + K)
  refine ⟨q, hq, ?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop ((L + K) * n)] with N hN
  intro x hx
  have inside (y : Site) (hy : latticeRadius (y - x.val) ≤ L*n) :
      y ∈ box ((L + K) * n) := by
    have hd : ‖latticePoint (n : ℝ)⁻¹ y - latticePoint (n : ℝ)⁻¹ x.val‖ ≤ L := by
      rw [← latticeRadius_div_eq_norm_sub, div_le_iff₀ (Nat.cast_pos.mpr hn)]
      exact_mod_cast hy
    apply mem_box_mul_of_latticePoint_norm_le hn
    rw [Nat.cast_add]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd (hk _ hx))
  constructor
  · exact fun y hy => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp (inside y hy)).trans hN)
  · intro y hy
    have hz : (0 : Site) ∈ box n := by simp [box, Fintype.mem_piFinset]
    simpa only [zero_add] using (hone n hn 0 hz).2 y.val (inside y.val hy.le)

end Ising3D
