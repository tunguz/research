import Magnetization.CertificateWeights
import Ising.Shared.MagneticField.Isotropic.Geometry

/-!
# Half-boundary bounds for cubic clusters

The lattice isoperimetric inequality gives the required bounds except
at sizes five and six. For these sizes, cut the cluster along a coordinate
plane. Bonds crossing the cut form a matching, so the isoperimetric
bounds on the two smaller parts suffice.
-/

namespace Magnetization.Certificate.Inner

open Finset Ising3D

/-- An outgoing bond in any coordinate direction is internal or exits the set. -/
theorem bonds_add_half (S : Finset Site) : (bonds S).card + isoFld_half S = 3 * S.card := by
  rw [bonds, card_filter, sum_product_right, Fin.sum_univ_three, isoFldG_half_eq_exits]
  have hp (i : Fin 3) :
      (∑ x ∈ S, if x + unitVec i ∈ S then 1 else 0) +
      (lowTG_exits (unitVec i) S).card = S.card := by
    rw [← card_filter, lowTG_exits]
    exact card_filter_add_card_filter_not _
  dsimp only
  have := hp 0
  have := hp 1
  have := hp 2
  omega

private lemma cut_bonds (S : Finset Site) (hs : 1 < S.card) :
    ∃ A B : Finset Site, 0 < A.card ∧ 0 < B.card ∧ A.card + B.card = S.card ∧
      (bonds S).card ≤ (bonds A).card + (bonds B).card + min A.card B.card := by
  have h : ∃ (i : Fin 3) (x y : Site), x ∈ S ∧ y ∈ S ∧ x i < y i := by
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hs
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hxy | hyx
    · exact ⟨i, x, y, hx, hy, hxy⟩
    · exact ⟨i, y, x, hy, hx, hyx⟩
  obtain ⟨i, x, y, hx, hy, hxy⟩ := h
  let A := S.filter (fun v ↦ v i ≤ x i)
  let B := S.filter (fun v ↦ ¬ v i ≤ x i)
  let C := A.filter (fun v ↦ v + unitVec i ∈ B)
  have hC : C.card ≤ min A.card B.card := by
    refine le_min (card_filter_le _ _) ?_
    refine card_le_card_of_injOn (fun v ↦ v + unitVec i) ?_ ?_
    · intro v hv
      exact (mem_filter.mp hv).2
    · intro v _ w _ hvw
      exact add_right_cancel hvw
  have hsub : bonds S ⊆ bonds A ∪ bonds B ∪ C.image (fun v ↦ (v, i)) := by
    rintro ⟨v, j⟩ hv
    have hm (T : Finset Site) : (v, j) ∈ bonds T ↔ v ∈ T ∧ v + unitVec j ∈ T := by
      simp [bonds]
    obtain ⟨hv, hw⟩ := (hm S).mp hv
    have hdir : (v + unitVec j) i = v i + if i = j then 1 else 0 := by
      simp [unitVec, Pi.single_apply]
    rw [mem_union, mem_union, hm A, hm B]
    by_cases hvx : v i ≤ x i
    · have hA : v ∈ A := mem_filter.mpr ⟨hv, hvx⟩
      by_cases hwx : (v + unitVec j) i ≤ x i
      · exact .inl (.inl ⟨hA, mem_filter.mpr ⟨hw, hwx⟩⟩)
      · have hij : i = j := by
          by_contra hn
          rw [ite_eq_right hn, add_zero] at hdir
          rw [hdir] at hwx
          exact hwx hvx
        subst j
        exact .inr (mem_image.mpr
          ⟨v, mem_filter.mpr ⟨hA, mem_filter.mpr ⟨hw, hwx⟩⟩, rfl⟩)
    · have hwx : ¬ (v + unitVec j) i ≤ x i := by split_ifs at hdir <;> omega
      exact .inl (.inr ⟨mem_filter.mpr ⟨hv, hvx⟩, mem_filter.mpr ⟨hw, hwx⟩⟩)
  exact ⟨A, B, card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩,
    card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, not_le.mpr hxy⟩⟩,
    card_filter_add_card_filter_not _,
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_image_le.trans hC)))⟩

private lemma half_lower (S : Finset Site) (k : ℕ) (hk : k ^ 3 < 27 * S.card ^ 2) :
    k < isoFld_half S := by
  by_contra! hn
  exact hk.not_ge ((isoFld_card_sq_le S).trans (Nat.pow_le_pow_left hn _))

private lemma small_bonds (S : Finset Site) :
    (S.card = 1 → (bonds S).card ≤ 0) ∧ (S.card = 2 → (bonds S).card ≤ 1) ∧
    (S.card = 3 → (bonds S).card ≤ 2) ∧ (S.card = 4 → (bonds S).card ≤ 4) ∧
    (S.card = 5 → (bonds S).card ≤ 6) := by
  have h := bonds_add_half S
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hs
  · have := half_lower S 2 (by rw [hs]; decide)
    omega
  · have := half_lower S 4 (by rw [hs]; decide)
    omega
  · have := half_lower S 6 (by rw [hs]; decide)
    omega
  · have := half_lower S 7 (by rw [hs]; decide)
    omega
  · have := half_lower S 8 (by rw [hs]; decide)
    omega

private lemma five_six_bonds (S : Finset Site) (hs : S.card = 5 ∨ S.card = 6) :
    (bonds S).card ≤ 2 * S.card - 5 := by
  obtain ⟨A, B, ha, hb, heq, hbonds⟩ := cut_bonds S (by omega)
  have hsmall (T : Finset Site) (h₁ : 0 < T.card) (h₂ : T.card ≤ 5) :
      (bonds T).card ≤ max (T.card - 1) (2 * T.card - 4) := by
    have := small_bonds T
    omega
  have hA := hsmall A ha (by omega)
  have hB := hsmall B hb (by omega)
  omega

/-- The half-boundary for 1, 2, 3, 4, 5, and at least 6 sites is at least
3, 5, 7, 8, 10, and 11, respectively. The estimate also applies to disconnected sets. -/
theorem minBoundary_cubic {S : Finset Ising3D.Site} (hs : S.Nonempty) :
    minBoundary (S.card - 1) ≤ 3 * S.card - (Ising3D.bonds S).card := by
  have hpos := card_pos.mpr hs
  have hb := bonds_add_half S
  by_cases h : S.card ≤ 6
  · have hsmall := small_bonds S
    have h56 := five_six_bonds S
    interval_cases S.card <;> norm_num [minBoundary] <;> omega
  · have hlow := half_lower S 10 (by
      have h7 := Nat.pow_le_pow_left (show 7 ≤ S.card by omega) 2
      omega)
    have hmin : minBoundary (S.card - 1) = 11 := by
      unfold minBoundary
      split <;> omega
    omega

end Magnetization.Certificate.Inner
