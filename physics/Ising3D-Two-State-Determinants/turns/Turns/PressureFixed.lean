import Turns.Pressure
import Ising.Shared.Consequences.Arithmetic.ModRule

/-!
# Rotation-invariant even subgraphs of free cubes

Rotating the three coordinates preserves a cube and cycles the bond
directions. Even subgraphs away from the fixed locus contribute multiples
of three, while a fixed subgraph with six times `j` bonds contributes at
degree `3 * j` of the half-degree polynomial.
-/

namespace Turns.Pressure

open Ising3D Finset

/-- The generating series for even edge sets fixed by cyclic coordinate rotation. -/
noncomputable def fixedSeries (m : ℕ) : PowerSeries ℤ :=
  ∑ E ∈ (evenSubsets (bonds (box (fun _ ↦ m)))).filter (fun E ↦ E.image cycBond = E),
    PowerSeries.X ^ (E.card / 6)

private theorem rotate_three (b : Bond) : cycBond (cycBond (cycBond b)) = b := by
  obtain ⟨x, d⟩ := b
  exact Prod.ext (cycSite_three x) ((by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) d)

/-- Each bond orbit has size three, and every even subgraph has even size. -/
theorem fixed_card {E : Finset Bond} (hE : IsEvenSet E) (hc : E.image cycBond = E) :
    6 ∣ E.card := by
  have hfree (b : Bond) (_ : b ∈ E) : cycBond b ≠ b := by
    intro he
    have hd : b.2 + 1 = b.2 := congrArg Prod.snd he
    exact (by decide : ∀ d : Fin 3, d + 1 ≠ d) b.2 hd
  have h3 := three_dvd_sum_of_cycle cycBond rotate_three (fun _ ↦ 1)
    (fun _ ↦ rfl) E (image_subset_iff.mp hc.subset) hfree
  have h3' : 3 ∣ E.card := Int.natCast_dvd_natCast.mp (by simpa using h3)
  have h2 := card_eq_two_mul_degree_halfMonomial E hE
  omega

private theorem rotate_cube {m : ℕ} {E : Finset Bond}
    (h : E ∈ evenSubsets (bonds (box (fun _ ↦ m)))) :
    E.image cycBond ∈ evenSubsets (bonds (box (fun _ ↦ m))) := by
  obtain ⟨hs, he⟩ := mem_evenSubsets.mp h
  refine mem_evenSubsets.mpr ⟨image_subset_iff.mpr ?_, (isEvenSet_image_cycBond _).mpr he⟩
  intro b hb
  obtain ⟨h₁, h₂⟩ := mem_bonds_iff.mp (hs hb)
  rw [mem_bonds_iff, cycBond, ← cycSite_unitVec, ← cycSite_add]
  exact ⟨mem_box.mpr fun d ↦ mem_box.mp h₁ (d + 2),
    mem_box.mpr fun d ↦ mem_box.mp h₂ (d + 2)⟩

/-- The empty edge set is the only invariant even edge set of degree zero. -/
theorem fixed_one (m : ℕ) : PowerSeries.constantCoeff (fixedSeries m) = 1 := by
  rw [fixedSeries, map_sum, sum_eq_single_of_mem ∅]
  · simp
  · exact mem_filter.mpr ⟨empty_mem_evenSubsets _, image_empty _⟩
  · intro E hE hne
    obtain ⟨he, hc⟩ := mem_filter.mp hE
    have h6 := fixed_card (mem_evenSubsets.mp he).2 hc
    have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp hne)
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : E.card / 6 ≠ 0)]

/-- Reduction modulo three retains precisely the invariant even subgraphs. -/
theorem fixed_congr (m n : ℕ) :
    (3 : ℤ) ∣ PowerSeries.coeff n
      ((isoPoly (bonds (box (fun _ ↦ m))) : PowerSeries ℤ) -
        PowerSeries.expand 3 three_ne_zero (fixedSeries m)) := by
  let S := evenSubsets (bonds (box (fun _ ↦ m)))
  let c (E : Finset Bond) := E.image cycBond
  let g (E : Finset Bond) : ℤ := if n = E.card / 2 then 1 else 0
  have hc (E) : c (c (c E)) = E := by
    simp only [c, image_image, Function.comp_def, rotate_three, image_id']
  have hg (E) : g (c E) = g E := by
    unfold g c
    rw [card_image_of_injective _ cycBond_injective]
  have hf : PowerSeries.coeff n (PowerSeries.expand 3 three_ne_zero (fixedSeries m)) =
      ∑ E ∈ S.filter (fun E ↦ c E = E), g E := by
    rw [fixedSeries, map_sum, map_sum]
    refine sum_congr rfl fun E hE ↦ ?_
    obtain ⟨he, hfix⟩ := mem_filter.mp hE
    have h6 := fixed_card (mem_evenSubsets.mp he).2 hfix
    rw [map_pow, PowerSeries.expand_X, ← pow_mul, PowerSeries.coeff_X_pow,
      show 3 * (E.card / 6) = E.card / 2 by omega]
  have hi : PowerSeries.coeff n (isoPoly (bonds (box (fun _ ↦ m))) : PowerSeries ℤ) =
      ∑ E ∈ S, g E := by
    rw [Polynomial.coeff_coe, isoPoly, Polynomial.finsetSum_coeff]
    exact sum_congr rfl fun E _ ↦ Polynomial.coeff_X_pow _ _
  rw [map_sub, hi, hf, ← sum_filter_add_sum_filter_not S (fun E ↦ c E = E),
    add_sub_cancel_left]
  refine three_dvd_sum_of_cycle c hc g hg _ ?_ (fun _ h ↦ (mem_filter.mp h).2)
  intro E hE
  obtain ⟨he, hfix⟩ := mem_filter.mp hE
  exact mem_filter.mpr ⟨rotate_cube he, fun h ↦ hfix (image_injective cycBond_injective h)⟩

end Turns.Pressure
