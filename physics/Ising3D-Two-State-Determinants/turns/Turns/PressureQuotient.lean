import Turns.PressureFixedTest

/-!
# One representative per orbit of bonds

Each orbit of bonds in a free cube has exactly one bond in the first
coordinate direction. Its three translates under rotation recover the
whole orbit.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- Representatives of the bond orbits in a cube of side `m`. -/
noncomputable def R (m : ℕ) : Finset Bond :=
  (bonds (box (fun _ ↦ m))).filter (fun b ↦ b.2 = 0)

/-- Take all three rotations of each representative. -/
def lift (F : Finset Bond) : Finset Bond :=
  F ∪ F.image cycBond ∪ F.image (cycBond ∘ cycBond)

theorem cycBond_three (b : Bond) : cycBond (cycBond (cycBond b)) = b := by
  obtain ⟨x, d⟩ := b
  exact Prod.ext (cycSite_three x) ((by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) d)

theorem lift_cyc (F : Finset Bond) : (lift F).image cycBond = lift F := by
  simp only [lift, image_union, image_image, Function.comp_def, cycBond_three, image_id']
  rw [union_comm _ F, ← union_assoc]

theorem lift_subset {m : ℕ} {F : Finset Bond} (h : F ⊆ R m) :
    lift F ⊆ bonds (box fun _ ↦ m) := by
  have hs : F ⊆ bonds (box fun _ ↦ m) := h.trans (filter_subset _ _)
  have hr (b : Bond) (hb : b ∈ bonds (box fun _ ↦ m)) : cycBond b ∈ bonds (box fun _ ↦ m) := by
    obtain ⟨h₁, h₂⟩ := mem_bonds_iff.mp hb
    rw [mem_bonds_iff, cycBond, ← cycSite_unitVec, ← cycSite_add]
    exact ⟨mem_box.mpr fun d ↦ mem_box.mp h₁ (d + 2),
      mem_box.mpr fun d ↦ mem_box.mp h₂ (d + 2)⟩
  exact union_subset (union_subset hs (image_subset_iff.mpr fun b hb ↦ hr b (hs hb)))
    (image_subset_iff.mpr fun b hb ↦ hr _ (hr b (hs hb)))

theorem lift_disjoint {m : ℕ} {F : Finset Bond} (h : F ⊆ R m) :
    Disjoint F (F.image cycBond) ∧ Disjoint (F ∪ F.image cycBond) (F.image (cycBond ∘ cycBond)) := by
  have h0 (b) (hb : b ∈ F) : b.2 = 0 := (mem_filter.mp (h hb)).2
  have h1 (b) (hb : b ∈ F.image cycBond) : b.2 = 1 := by
    obtain ⟨b, hbF, rfl⟩ := mem_image.mp hb
    simp [cycBond, h0 b hbF]
  have h2 (b) (hb : b ∈ F.image (cycBond ∘ cycBond)) : b.2 = 2 := by
    obtain ⟨b, hbF, rfl⟩ := mem_image.mp hb
    simp only [Function.comp_apply, cycBond, h0 b hbF]
    rfl
  constructor
  · refine disjoint_left.mpr fun b hb hc ↦ ?_
    exact (by decide : (0 : Fin 3) ≠ 1) ((h0 b hb).symm.trans (h1 b hc))
  · refine disjoint_left.mpr fun b hb hc ↦ ?_
    rcases mem_union.mp hb with hb | hb
    · exact (by decide : (0 : Fin 3) ≠ 2) ((h0 b hb).symm.trans (h2 b hc))
    · exact (by decide : (1 : Fin 3) ≠ 2) ((h1 b hb).symm.trans (h2 b hc))

theorem lift_card {m : ℕ} {F : Finset Bond} (h : F ⊆ R m) : (lift F).card = 3 * F.card := by
  obtain ⟨h01, h012⟩ := lift_disjoint h
  rw [lift, card_union_of_disjoint h012, card_union_of_disjoint h01,
    card_image_of_injective _ cycBond_injective,
    card_image_of_injective _ (cycBond_injective.comp cycBond_injective)]
  omega

/-- Lifting the first-direction bonds of an invariant edge set recovers it. -/
theorem lift_filter {E : Finset Bond} (he : E.image cycBond = E) :
    lift (E.filter fun b ↦ b.2 = 0) = E := by
  have hc := image_subset_iff.mp he.subset
  have hs := filter_subset (fun b : Bond ↦ b.2 = 0) E
  apply Subset.antisymm
  · exact union_subset (union_subset hs (image_subset_iff.mpr fun b hb ↦ hc b (hs hb)))
      (image_subset_iff.mpr fun b hb ↦ hc _ (hc b (hs hb)))
  intro b hb
  rcases (by decide : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2) b.2 with h | h | h
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb, h⟩))
  · refine mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨cycBond (cycBond b), mem_filter.mpr ⟨hc _ (hc _ hb), ?_⟩, cycBond_three b⟩))
    change b.2 + 1 + 1 = 0
    rw [h]
    decide
  · refine mem_union_right _ (mem_image.mpr
      ⟨cycBond b, mem_filter.mpr ⟨hc _ hb, ?_⟩, cycBond_three b⟩)
    change b.2 + 1 = 0
    rw [h]
    decide

/-- The first-direction bonds of a lift are exactly its representatives. -/
theorem filter_lift {m : ℕ} {F : Finset Bond} (h : F ⊆ R m) :
    (lift F).filter (fun b ↦ b.2 = 0) = F := by
  have h0 (b) (hb : b ∈ F) : b.2 = 0 := (mem_filter.mp (h hb)).2
  ext b
  constructor
  · intro hb
    obtain ⟨hmem, hd⟩ := mem_filter.mp hb
    simp only [lift, mem_union] at hmem
    rcases hmem with (hf | hf) | hf
    · exact hf
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
      change a.2 + 1 = 0 at hd
      rw [h0 _ ha] at hd
      exact False.elim ((by decide : (0 : Fin 3) + 1 ≠ 0) hd)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
      change a.2 + 1 + 1 = 0 at hd
      rw [h0 _ ha] at hd
      exact False.elim ((by decide : (0 : Fin 3) + 1 + 1 ≠ 0) hd)
  · intro hb
    exact mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hb), h0 b hb⟩

open scoped Classical in
/-- Count the fixed subgraphs of size `6j` by choosing `2j` representatives. -/
theorem fixedCount_eq_reps (m j : ℕ) :
    fixedCount m j = ((((R m).powerset.filter (fun F ↦ IsEvenSet (lift F))).filter
      (fun F ↦ F.card = 2 * j)).card : ℤ) := by
  unfold fixedCount
  apply congrArg (fun n : ℕ ↦ (n : ℤ))
  refine card_bij' (fun E _ ↦ E.filter fun b ↦ b.2 = 0) (fun F _ ↦ lift F) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨h, hc, hj⟩ := mem_filter.mp hE
    obtain ⟨hs, he⟩ := mem_evenSubsets.mp h
    have hR : E.filter (fun b ↦ b.2 = 0) ⊆ R m := filter_subset_filter _ hs
    have hcard := lift_card hR
    rw [lift_filter hc] at hcard
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hR, by rwa [lift_filter hc]⟩,
      by omega⟩
  · intro F hF
    obtain ⟨h, hj⟩ := mem_filter.mp hF
    obtain ⟨hs, he⟩ := mem_filter.mp h
    have hR := mem_powerset.mp hs
    exact mem_filter.mpr ⟨mem_evenSubsets.mpr ⟨lift_subset hR, he⟩, lift_cyc F,
      by rw [lift_card hR, hj]; ring⟩
  · exact fun E hE ↦ lift_filter (mem_filter.mp hE).2.1
  · exact fun F hF ↦ filter_lift (mem_powerset.mp (mem_filter.mp (mem_filter.mp hF).1).1)

end Turns.Pressure
