import Magnetization.SpinLaws
import Magnetization.SpinFlip
import Magnetization.Ghost

/-!
# Covariance from two replicas

For two distinct sites the unnormalized covariance is four times the
determinant of the table of their joint weights. Spin reversal turns
the two products in this determinant into the empty and singleton
instances of the two-copy identity. The remaining table on the
complement of the ghost component has zero field.
-/

namespace Magnetization.SpinGraph

open Finset Ising3D

variable {V : Type} [DecidableEq V]

private theorem table_sum (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    {i j : V} (hne : i ≠ j) (g : ℝ → ℝ → ℝ) :
    (∑ s ∈ A.powerset, g (spin s i) (spin s j) * boltz E K h A s) =
      g 1 1 * marg E K h A {i, j} ∅ + g (-1) 1 * marg E K h A {i, j} {i} +
      g 1 (-1) * marg E K h A {i, j} {j} + g (-1) (-1) * marg E K h A {i, j} {i, j} := by
  simp only [marg, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hu : s ∩ {i, j} =
      (if i ∈ s then (if j ∈ s then {i, j} else {i}) else (if j ∈ s then {j} else ∅)) := by
    ext x
    split_ifs <;> simp only [mem_inter, mem_insert, mem_singleton, notMem_empty] <;> grind
  have hfi : ({i, j} : Finset V) ≠ {i} := by
    intro he
    have hx : j ∈ ({i, j} : Finset V) := by simp
    rw [he, mem_singleton] at hx
    exact hne hx.symm
  have hfj : ({i, j} : Finset V) ≠ {j} := by
    intro he
    have hx : i ∈ ({i, j} : Finset V) := by simp
    rw [he, mem_singleton] at hx
    exact hne hx
  have hem (x : V) (t : Finset V) : (∅ : Finset V) ≠ insert x t :=
    (insert_nonempty x t).ne_empty.symm
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [hu, hi, hj, spin, hne, Ne.symm hne, hfi, hfi.symm, hfj, hfj.symm, hem,
      (singleton_nonempty i).ne_empty.symm, (singleton_nonempty j).ne_empty.symm]

private theorem table_entries (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    {i j : V} (hne : i ≠ j) :
    let M := marg E K h A {i, j}
    part E K h A = M ∅ + M {i} + M {j} + M {i, j} ∧
    pairNum E K h A i j = M ∅ - M {i} - M {j} + M {i, j} ∧
    meanNum E K h A i = M ∅ - M {i} + M {j} - M {i, j} ∧
    meanNum E K h A j = M ∅ + M {i} - M {j} - M {i, j} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [part] using table_sum E K h A hne (fun _ _ => 1)
  · simpa [pairNum, sub_eq_add_neg] using table_sum E K h A hne (· * ·)
  · simpa [meanNum, sub_eq_add_neg] using table_sum E K h A hne (fun a _ => a)
  · simpa [meanNum, sub_eq_add_neg] using table_sum E K h A hne (fun _ b => b)

private theorem flip_table (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    {i j : V} (ht : {i, j} ⊆ A) (hne : i ≠ j) :
    marg E K (-h) A {i, j} ∅ = marg E K h A {i, j} {i, j} ∧
    marg E K (-h) A {i, j} {i} = marg E K h A {i, j} {j} := by
  have hi : ({i, j} : Finset V) \ {i} = {j} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton]
    grind
  rw [marg_neg E K h A _ _ ht (empty_subset _), sdiff_empty,
    marg_neg E K h A _ _ ht (by simp), hi]
  exact ⟨rfl, rfl⟩

private theorem zero_table (E : Finset (V × V)) (K : ℝ) (A : Finset V)
    {i j : V} (ht : {i, j} ⊆ A) (hne : i ≠ j) :
    part E K 0 A * pairNum E K 0 A i j =
      4 * (marg E K 0 A {i, j} ∅ ^ 2 - marg E K 0 A {i, j} {i} ^ 2) := by
  obtain ⟨hz, hp, -⟩ := table_entries E K 0 A hne
  obtain ⟨he, hs⟩ := flip_table E K 0 A ht hne
  rw [neg_zero] at he hs
  rw [hz, hp, ← he, ← hs]
  ring

/-- The unnormalized covariance is a sum of zero-field pair weights
over the complements of the possible ghost components. -/
theorem paired_cov (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    cov E K h A i j * (part E K h A)^2 =
      ∑ S ∈ (A \ {i, j}).powerset, ghost E K h S * part E K 0 (A \ S) *
        pairNum E K 0 (A \ S) i j := by
  have ht : {i, j} ⊆ A := insert_subset hi (singleton_subset_iff.mpr hj)
  have he := two_copy E K h A {i, j} ∅ ht
  have hs := two_copy E K h A {i, j} {i} ht
  obtain ⟨he', hs'⟩ := flip_table E K h A ht hne
  rw [he'] at he
  rw [hs'] at hs
  calc
    _ = part E K h A * pairNum E K h A i j - meanNum E K h A i * meanNum E K h A j := by
      have hz := (part_pos E K h A).ne'
      unfold cov mean
      field_simp
    _ = 4 * (marg E K h A {i, j} ∅ * marg E K h A {i, j} {i, j} -
        marg E K h A {i, j} {i} * marg E K h A {i, j} {j}) := by
      obtain ⟨hz, hp, hmi, hmj⟩ := table_entries E K h A hne
      rw [hz, hp, hmi, hmj]
      ring
    _ = _ := by
      rw [he, hs, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hsub : {i, j} ⊆ A \ S := by
        intro x hx
        exact mem_sdiff.mpr ⟨ht hx, fun h => (mem_sdiff.mp (mem_powerset.mp hS h)).2 hx⟩
      rw [mul_assoc (ghost _ _ _ _), zero_table E K (A \ S) hsub hne]
      ring

private theorem singleton_entries (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i : V) :
    part E K h A = marg E K h A {i} ∅ + marg E K h A {i} {i} ∧
    meanNum E K h A i = marg E K h A {i} ∅ - marg E K h A {i} {i} ∧
    pairNum E K h A i i = part E K h A := by
  have hi (s : Finset V) : s ∩ {i} = if i ∈ s then {i} else ∅ := by
    ext x
    split_ifs <;> simp only [mem_inter, mem_singleton, notMem_empty] <;> grind
  simp only [marg, meanNum, pairNum, part, ← sum_add_distrib, ← sum_sub_distrib]
  refine ⟨sum_congr rfl ?_, sum_congr rfl ?_, sum_congr rfl ?_⟩ <;>
    intro s _ <;> by_cases hs : i ∈ s <;>
    simp [hi, hs, spin, (singleton_nonempty i).ne_empty.symm]

private theorem paired_diag (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i : V) (hi : i ∈ A) :
    cov E K h A i i * (part E K h A)^2 =
      ∑ S ∈ (A \ {i}).powerset, ghost E K h S * part E K 0 (A \ S) *
        pairNum E K 0 (A \ S) i i := by
  have ht : {i} ⊆ A := singleton_subset_iff.mpr hi
  have he := two_copy E K h A {i} ∅ ht
  rw [marg_neg E K h A _ _ ht (empty_subset _), sdiff_empty] at he
  obtain ⟨hz, hm, hp⟩ := singleton_entries E K h A i
  calc
    _ = part E K h A ^ 2 - (meanNum E K h A i)^2 := by
      have hne := (part_pos E K h A).ne'
      rw [cov, mean, hp, div_self hne]
      field_simp
    _ = 4 * (marg E K h A {i} ∅ * marg E K h A {i} {i}) := by rw [hz, hm]; ring
    _ = _ := by
      rw [he, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      have hsub : {i} ⊆ A \ S := by
        intro x hx
        exact mem_sdiff.mpr ⟨ht hx, fun h => (mem_sdiff.mp (mem_powerset.mp hS h)).2 hx⟩
      have hs := marg_neg E K 0 (A \ S) _ _ hsub (empty_subset _)
      rw [neg_zero, sdiff_empty] at hs
      obtain ⟨hz', _, hp'⟩ := singleton_entries E K 0 (A \ S) i
      rw [hp', hz', ← hs]
      ring

/-- The decomposition also applies to the on-site variance, where
the two spin insertions cancel. -/
theorem paired_cov_all (E : Finset (V × V)) (K h : ℝ) (A : Finset V)
    (i j : V) (hi : i ∈ A) (hj : j ∈ A) :
    cov E K h A i j * (part E K h A)^2 =
      ∑ S ∈ (A \ {i, j}).powerset, ghost E K h S * part E K 0 (A \ S) *
        pairNum E K 0 (A \ S) i j := by
  by_cases hne : i = j
  · subst j
    simpa using paired_diag E K h A i hi
  · exact paired_cov E K h A i j hi hj hne

end Magnetization.SpinGraph
