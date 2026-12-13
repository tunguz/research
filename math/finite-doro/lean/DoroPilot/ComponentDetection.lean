import Mathlib

/-!
# Detecting a finite group using its subnormal subgroups

This proves the special consequence of generalized Fitting theory needed for Theorem 3.4.
A central subgroup containing all subnormal prime-power subgroups and all components is
the whole group. A minimal subnormal subgroup outside it would be either nilpotent or
perfect with simple central quotient.
-/

namespace Doro

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup containing a Sylow subgroup for every prime has index one. -/
theorem eq_top_of_contains_sylows (B : Subgroup G)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ P : Sylow p G, (P : Subgroup G) ≤ B) :
    B = ⊤ := by
  apply Subgroup.index_eq_one.mp
  by_contra hindex
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hindex
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h p
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le hP))

/-- The portion of generalized Fitting self-centralization used in the zero-core proof.
The component hypothesis uses the intrinsic central quotient of each subnormal subgroup. -/
theorem eq_top_of_subnormal_pGroups_and_components (D : Subgroup G)
    (hcentral : D ≤ center G)
    (hp : ∀ (p : ℕ) [Fact p.Prime] (P : Subgroup G), P.IsSubnormal → IsPGroup p P → P ≤ D)
    (hc : ∀ H : Subgroup G, H.IsSubnormal → Group.IsPerfect H →
      IsSimpleGroup (H ⧸ center H) → H ≤ D) : D = ⊤ := by
  classical
  by_contra hD
  let bad (H : Subgroup G) := H.IsSubnormal ∧ ¬ H ≤ D
  obtain ⟨H, hmin⟩ := exists_minimal_of_wellFoundedLT bad
    ⟨⊤, IsSubnormal.top, fun ht => hD (top_unique ht)⟩
  obtain ⟨hsub, hout⟩ := hmin.prop
  have small (N : Subgroup H) [N.Normal] (hN : N ≠ ⊤) : N ≤ center H := by
    have ltH : N.map H.subtype < H := by
      simpa only [Subgroup.map_top, Subgroup.range_subtype] using
        (map_subtype_lt_map_subtype (G' := H)).2 hN.lt_top
    have hin : N.map H.subtype ≤ D := by
      by_contra hn
      have hbad : bad (N.map H.subtype) := ⟨(inferInstance : N.Normal).isSubnormal.trans' hsub, hn⟩
      exact ltH.not_ge (hmin.le_of_le hbad ltH.le)
    intro x hx
    apply mem_center_iff.mpr
    intro y
    apply Subtype.ext
    exact (mem_center_iff.mp (hcentral (hin (mem_map_of_mem _ hx)))) y.val
  have hnil : ¬ Group.IsNilpotent H := by
    intro h
    let := h
    have he : D.comap H.subtype = ⊤ := by
      apply eq_top_of_contains_sylows
      intro p hprime
      let P : Sylow p H := Classical.arbitrary _
      refine ⟨P, ?_⟩
      apply Subgroup.map_le_iff_le_comap.mp
      exact hp p _ ((inferInstance : (P : Subgroup H).Normal).isSubnormal.trans' hsub)
        (P.isPGroup.map H.subtype)
    exact hout fun x hx => (show (⟨x,hx⟩ : H) ∈ D.comap H.subtype from he ▸ mem_top _)
  have noncentral : ¬ commutator H ≤ center H := by
    intro h
    apply hnil
    apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    refine ⟨2, Subgroup.lowerCentralSeries_succ_eq_bot ⊤ (n := 1) ?_⟩
    rwa [Subgroup.top_lowerCentralSeries_one]
  have perfect : Group.IsPerfect H := by
    constructor
    by_contra hn
    exact noncentral (small _ hn)
  have simple : IsSimpleGroup (H ⧸ center H) := by
    have nz : center H ≠ ⊤ := by
      intro hz
      exact noncentral (hz ▸ le_top)
    let := QuotientGroup.nontrivial_iff.mpr nz
    constructor
    intro N hnorm
    let q := QuotientGroup.mk' (center H)
    by_cases ht : N.comap q = ⊤
    · right
      apply top_unique
      intro x _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center H) x
      exact (show x ∈ N.comap q from ht ▸ mem_top _)
    · left
      apply le_bot_iff.mp
      intro x hx
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center H) x
      exact (QuotientGroup.eq_one_iff x).mpr (small (N.comap q) ht hx)
  exact hout (hc H hsub perfect simple)

end Doro
