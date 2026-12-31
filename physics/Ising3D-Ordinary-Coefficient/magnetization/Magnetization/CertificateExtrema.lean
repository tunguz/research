import Magnetization.CertificateCubic

/-!
# A low-degree site away from the root

The coordinate sum increases by one along every positive unit step.
At a maximum only the three negative directions remain available, and
at a minimum only the positive ones do.
-/

namespace Magnetization.Certificate.Inner

open Ising3D Magnetization.Certificate.Outer Finset

private def level (y : Site) : ℤ := ∑ i, y i

private theorem level_step (y : Site) (i : Fin 3) :
    level (y + unitVec i) = level y + 1 := by
  simp [level, Pi.add_apply, sum_add_distrib, unitVec, Pi.single_apply]

private theorem degree_at_max {y : Site} {S : Finset Site}
    (h : ∀ v ∈ S, level v ≤ level y) :
    (nbr cubic (S.erase y) y).card ≤ 3 := by
  have hs : nbr cubic (S.erase y) y ⊆ univ.image (fun i ↦ y - unitVec i) := by
    intro v hv
    obtain ⟨hs, ha⟩ := mem_filter.mp hv
    have hb := h v (mem_of_mem_erase hs)
    obtain ⟨i, hstep | hstep⟩ := cubic_adj.mp ha
    · rw [← hstep, level_step] at hb
      omega
    · exact mem_image.mpr ⟨i, mem_univ _, (eq_sub_iff_add_eq.mpr hstep).symm⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

private theorem degree_at_min {y : Site} {S : Finset Site}
    (h : ∀ v ∈ S, level y ≤ level v) :
    (nbr cubic (S.erase y) y).card ≤ 3 := by
  have hs : nbr cubic (S.erase y) y ⊆ univ.image (fun i ↦ y + unitVec i) := by
    intro v hv
    obtain ⟨hs, ha⟩ := mem_filter.mp hv
    have hb := h v (mem_of_mem_erase hs)
    obtain ⟨i, hstep | hstep⟩ := cubic_adj.mp ha
    · exact mem_image.mpr ⟨i, mem_univ _, hstep⟩
    · rw [← hstep, level_step] at hb
      omega
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

/-- Every nonsingleton finite set has a site of degree at most three
distinct from the specified root. Connectivity is unnecessary here. -/
theorem small_degree_cubic {x : Site} {S : Finset Site} (hx : x ∈ S) (hc : 1 < S.card) :
    ∃ y ∈ S, y ≠ x ∧ (nbr cubic (S.erase y) y).card ≤ 3 := by
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image level ⟨x, hx⟩
  by_cases hyx : y = x
  · subst y
    obtain ⟨z, hz, hmin⟩ := S.exists_min_image level ⟨x, hx⟩
    by_cases hzx : z = x
    · subst z
      obtain ⟨v, hv, hvx⟩ := exists_mem_ne hc x
      exact ⟨v, hv, hvx, degree_at_max (fun w hw ↦ (hmax w hw).trans (hmin v hv))⟩
    · exact ⟨z, hz, hzx, degree_at_min hmin⟩
  · exact ⟨y, hy, hyx, degree_at_max hmax⟩

end Magnetization.Certificate.Inner
