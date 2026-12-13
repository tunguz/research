import Mathlib.GroupTheory.Nilpotent
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Card

/-!
# The conjugate-pair criterion for the normal closure

This is the element form of the Baer–Suzuki theorem used at the end of Lemma 5.1.
The proof follows the two maximal-intersection arguments in Richard Foote's exposition
of the elementary proof in §1.1 of *Burnside, Baer–Suzuki and Thompson*.
-/

namespace Doro

open Subgroup

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Inside a finite p-group, a set normalized by each of its own elements can be enlarged
by another element of the conjugation-stable set which still normalizes the original set. -/
private theorem exists_normalizing_element (P : Subgroup G) (hp : IsPGroup p P)
    {X Y : Set G} (stable : ∀ a : G, a ∈ normalizer X)
    (hYP : Y ⊆ P) (hYX : Y ⊆ X) (hYY : Y ⊆ normalizer Y)
    (outside : ∃ x ∈ X, x ∈ P ∧ x ∉ Y) :
    ∃ x ∈ X, x ∈ P ∧ x ∉ Y ∧ x ∈ normalizer Y := by
  classical
  let D := (normalizer Y).comap P.subtype
  by_cases hD : D = ⊤
  · obtain ⟨x, hx, hxP, hxY⟩ := outside
    exact ⟨x, hx, hxP, hxY, show (⟨x, hxP⟩ : P) ∈ D from hD.symm ▸ Subgroup.mem_top _⟩
  let := hp.isNilpotent
  have hgrowth := Group.normalizerCondition_of_isNilpotent D (lt_top_iff_ne_top.mpr hD)
  obtain ⟨b, hb, hbn⟩ := Set.not_subset.mp (SetLike.coe_ssubset_coe.mpr hgrowth).2
  have hmove : ¬ MulAut.conj (b : G) '' Y ⊆ Y := by
    intro he
    apply hbn
    apply mem_normalizer_iff_conj_image_eq.mpr
    exact Set.eq_of_subset_of_ncard_le he
      (Set.ncard_image_of_injective Y (MulAut.conj (b : G)).injective).ge
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := Set.not_subset.mp hmove
  let y' : P := ⟨y, hYP hy⟩
  have hd : y' ∈ D := hYY hy
  have hz : b * y' * b⁻¹ ∈ D := (mem_normalizer_iff.mp hb y').mp hd
  exact ⟨_, (mem_set_normalizer_iff.mp (stable b) y).mp (hYX hy),
    (b * y' * b⁻¹).property, hn, hz⟩

/-- A conjugation-invariant set whose pairs generate p-groups generates a p-group. -/
theorem isPGroup_closure_of_conjugationStable_pairs {X : Set G}
    (stable : ∀ a : G, a ∈ normalizer X)
    (pairs : ∀ x ∈ X, ∀ y ∈ X, IsPGroup p (closure ({x, y} : Set G))) :
    IsPGroup p (closure X) := by
  classical
  let pGroups : Set (Subgroup G) := {P | IsPGroup p P}
  let trace (P : Subgroup G) : Set G := X ∩ (P : Set G)
  obtain ⟨P, hP, hmaxP⟩ := Set.Finite.exists_maximalFor trace pGroups (Set.toFinite _)
    ⟨⊥, IsPGroup.of_bot⟩
  change IsPGroup p P at hP
  by_contra hfail
  have hex : ¬ X ⊆ P := fun h => hfail (hP.to_le ((Subgroup.closure_le _).2 h))
  obtain ⟨v, hv, hvP⟩ := Set.not_subset.mp hex
  let candidates : Set (Subgroup G) := {Q | IsPGroup p Q ∧ ∃ u ∈ X, u ∈ Q ∧ u ∉ P}
  let overlap (Q : Subgroup G) : Set G := trace P ∩ (Q : Set G)
  have hne : candidates.Nonempty := ⟨closure {v, v}, pairs v hv v hv, v, hv,
    subset_closure (by simp), hvP⟩
  obtain ⟨Q, ⟨hQ, hout⟩, hmaxQ⟩ := Set.Finite.exists_maximalFor overlap candidates
    (Set.toFinite _) hne
  let Y := overlap Q
  have ynorm : Y ⊆ normalizer Y := by
    intro y hy
    have hyP := mem_normalizer_iff.mp (le_normalizer hy.1.2)
    have hyQ := mem_normalizer_iff.mp (le_normalizer hy.2)
    exact fun u => and_congr (and_congr (mem_set_normalizer_iff.mp (stable y) u) (hyP u)) (hyQ u)
  have hpOut : ∃ z ∈ X, z ∈ P ∧ z ∉ Y := by
    by_contra! h
    have incl : trace P ⊆ trace Q := fun x hx => ⟨hx.1, (h x hx.1 hx.2).2⟩
    obtain ⟨u, hu, huQ, huP⟩ := hout
    exact huP ((hmaxP (show Q ∈ pGroups from hQ) incl (show u ∈ trace Q from ⟨hu, huQ⟩)).2)
  obtain ⟨z, hz, hzP, hzY, hzn⟩ := exists_normalizing_element P hP (Y := Y) stable
    (fun _ h => h.1.2) (fun _ h => h.1.1) ynorm hpOut
  obtain ⟨u₀, hu₀, hu₀Q, hu₀P⟩ := hout
  obtain ⟨u, hu, huQ, huY, hun⟩ := exists_normalizing_element Q hQ (Y := Y) stable
    (fun _ h => h.2) (fun _ h => h.1.1) ynorm ⟨u₀, hu₀, hu₀Q, fun h => hu₀P h.1.2⟩
  let A := closure ({z, u} : Set G)
  let B := closure Y
  let T := A ⊔ B
  have hAB : A ≤ normalizer B := by
    apply (Subgroup.closure_le _).2
    apply Set.Subset.trans _ (normalizer_le_normalizer_closure Y)
    exact Set.insert_subset_iff.mpr ⟨hzn, Set.singleton_subset_iff.mpr hun⟩
  have hB : IsPGroup p B := hP.to_le ((Subgroup.closure_le _).2 fun _ h => h.1.2)
  have hT : IsPGroup p T := (pairs z hz u hu).to_sup_of_normal_right' hB hAB
  have hzT : z ∈ T := (show A ≤ T from le_sup_left) (subset_closure (by simp))
  have huT : u ∈ T := (show A ≤ T from le_sup_left) (subset_closure (by simp))
  have hnew : T ∈ candidates := ⟨hT, u, hu, huT, fun huP => huY ⟨⟨hu, huP⟩, huQ⟩⟩
  have incl : overlap Q ⊆ overlap T := fun _ h =>
    ⟨h.1, (show B ≤ T from le_sup_right) (subset_closure h)⟩
  exact hzY (hmaxQ hnew incl (show z ∈ overlap T from ⟨⟨hz, hzP⟩, hzT⟩))

/-- The normal closure of an element is a p-group if every pair consisting of that element
and one of its conjugates generates a p-group. -/
theorem isPGroup_normalClosure_of_conjugatePairs (t : G)
    (pairs : ∀ g : G, IsPGroup p (closure ({t, g * t * g⁻¹} : Set G))) :
    IsPGroup p (normalClosure ({t} : Set G)) := by
  let X := Group.conjugatesOfSet ({t} : Set G)
  apply isPGroup_closure_of_conjugationStable_pairs (X := X)
  · intro a x
    refine ⟨fun h => Group.conj_mem_conjugatesOfSet h, fun h => ?_⟩
    simpa [mul_assoc] using Group.conj_mem_conjugatesOfSet (c := a⁻¹) h
  · intro x hx y hy
    have cx : IsConj t x := by
      obtain ⟨w, hw, hwx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      exact (Set.mem_singleton_iff.mp hw) ▸ hwx
    have cy : IsConj t y := by
      obtain ⟨w, hw, hwy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      exact (Set.mem_singleton_iff.mp hw) ▸ hwy
    obtain ⟨a, rfl⟩ := isConj_iff.mp cx
    obtain ⟨b, rfl⟩ := isConj_iff.mp cy
    have h := (pairs (a⁻¹ * b)).map (MulAut.conj a).toMonoidHom
    rw [MonoidHom.map_closure] at h
    change IsPGroup p (closure ((MulAut.conj a) '' {t, (a⁻¹ * b) * t * (a⁻¹ * b)⁻¹})) at h
    rwa [Set.image_pair, MulAut.conj_apply, MulAut.conj_apply,
      show a * (a⁻¹ * b * t * (a⁻¹ * b)⁻¹) * a⁻¹ = b * t * b⁻¹ by group] at h

end Doro
