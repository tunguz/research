import Turns.CircuitRelations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Rank of a circuit

A signed integral relation supported on a circuit is proportional to its positive
relation. Subtracting at the largest ratio creates a nonnegative relation with a
missing coordinate, so it must vanish. Thus deleting any one column gives a linearly
independent family over the integers.
-/

namespace Turns.Circuit

open Finset

variable {ι κ : Type*} [Fintype ι] {u : ι → κ → ℤ} {a : ι → ℕ}

/-- An integral relation on a circuit is proportional to the circuit, with
denominators cleared at some nonzero coordinate. -/
theorem IsCircuit.proportional (ha : IsCircuit u a) (z : ι → ℤ)
    (hs : ∀ i, a i = 0 → z i = 0) (hz : ∀ k, ∑ i, z i * u i k = 0) :
    ∃ j ∈ supp a, ∀ i, z j * (a i : ℤ) = (a j : ℤ) * z i := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha.2.1
  obtain ⟨j, hj, hmax⟩ := (supp a).exists_max_image
    (fun i => (z i : ℚ) / a i) ⟨t, mem_supp.mpr ht⟩
  have hle (i : ι) : 0 ≤ z j * (a i : ℤ) - (a j : ℤ) * z i := by
    by_cases hi : a i = 0
    · simp [hi, hs i hi]
    have h := (div_le_div_iff₀
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi) : 0 < (a i : ℚ))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_supp.mp hj)) : 0 < (a j : ℚ))).mp
      (hmax i (mem_supp.mpr hi))
    rw [sub_nonneg, mul_comm (a j : ℤ)]
    exact_mod_cast h
  let r := fun i => (z j * (a i : ℤ) - (a j : ℤ) * z i).toNat
  have hr : IsRelation u r := by
    intro k
    simp only [r, Int.toNat_of_nonneg (hle _), sub_mul, mul_assoc]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ha.1 k, hz k]
    simp
  have hsub : supp r ⊆ supp a := supp_subset_iff.mpr fun i hi => by simp [r, hi, hs i hi]
  have hr0 : r = 0 := by
    by_contra h
    have hmem := mem_supp.mp (ha.2.2.2 r hr h hsub hj)
    exact hmem (by simp [r, mul_comm])
  refine ⟨j, hj, fun i => sub_eq_zero.mp ?_⟩
  rw [← Int.toNat_of_nonneg (hle i)]
  change (r i : ℤ) = 0
  simp [hr0]

/-- Every proper deletion of one supporting index leaves independent columns. -/
theorem IsCircuit.linearIndependent_erase [DecidableEq ι] (ha : IsCircuit u a)
    {t : ι} (ht : t ∈ supp a) :
    LinearIndependent ℤ (fun i : ↥((supp a).erase t) => u i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let s := (supp a).erase t
  let z : ι → ℤ := fun i => if h : i ∈ s then g ⟨i, h⟩ else 0
  have hs (i : ι) (hi : a i = 0) : z i = 0 := by simp [z, s, hi]
  have hz (k : κ) : ∑ i, z i * u i k = 0 := by
    rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [z, hi]),
      sum_subtype s (fun i => Iff.rfl)]
    have H := congrFun hg k
    rw [Finset.sum_apply] at H
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Pi.zero_apply] at H
    simpa only [z, dite_eq_left (Subtype.property _)] using H
  obtain ⟨j, hj, he⟩ := ha.proportional z hs hz
  have hzt : z t = 0 := by simp [z, s]
  have hzj : z j = 0 := by
    have h := he t
    rw [hzt, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast mem_supp.mp ht)
  intro i
  have h := he i
  rw [hzj, zero_mul] at h
  have hzi := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast mem_supp.mp hj)
  simpa [z, i.property] using hzi

/-- The displacement columns on a circuit have rank exactly the support size minus one. -/
theorem IsCircuit.finrank_span_add_one (ha : IsCircuit u a) :
    (Set.range (fun i : ↥(supp a) => u i)).finrank ℤ + 1 = (supp a).card := by
  classical
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha.2.1
  have ht' : t ∈ supp a := mem_supp.mpr ht
  have hdep : ¬ LinearIndependent ℤ (fun i : ↥(supp a) => u i) := by
    intro hli
    have hs : ∑ i : ↥(supp a), (a i : ℤ) • u i = 0 := by
      funext k
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Pi.zero_apply]
      have h := ha.1 k
      rw [← sum_subset (subset_univ (supp a)) (fun i _ hi => by
        simp only [mem_supp, ne_eq, not_not] at hi
        simp [hi]), sum_subtype (supp a) (fun i => Iff.rfl)] at h
      exact h
    have hz := Fintype.linearIndependent_iff.mp hli (fun i => (a i : ℤ)) hs ⟨t, ht'⟩
    exact (mem_supp.mp ht') (Int.ofNat_eq_zero.mp hz)
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_coe, not_le] at hdep
  apply Nat.le_antisymm hdep
  have hsub : Set.range (fun i : ↥((supp a).erase t) => u i) ⊆
      Set.range (fun i : ↥(supp a) => u i) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.val, (mem_erase.mp i.property).2⟩, rfl⟩
  have := Module.Finite.span_of_finite ℤ (Set.finite_range (fun i : ↥(supp a) => u i))
  have hle := Submodule.finrank_mono (Submodule.span_mono (R := ℤ) hsub)
  rw [finrank_span_eq_card (ha.linearIndependent_erase ht'), Fintype.card_coe] at hle
  rw [← card_erase_add_one ht']
  exact Nat.add_le_add_right hle 1

/-- In displacement dimension `d`, a circuit uses at most `d + 1` monomials. -/
theorem IsCircuit.card_supp_le [Fintype κ] (ha : IsCircuit u a) :
    (supp a).card ≤ Fintype.card κ + 1 := by
  classical
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha.2.1
  have ht' : t ∈ supp a := mem_supp.mpr ht
  have h := (ha.linearIndependent_erase ht').fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_pi] at h
  rw [← Finset.card_erase_add_one ht']
  exact Nat.add_le_add_right h 1

/-- In the cubic problem, each circuit uses at most four monomials. -/
theorem IsCircuit.card_supp_le_four {u : ι → Fin 3 → ℤ} (ha : IsCircuit u a) :
    (supp a).card ≤ 4 := by
  simpa using ha.card_supp_le

end Turns.Circuit
