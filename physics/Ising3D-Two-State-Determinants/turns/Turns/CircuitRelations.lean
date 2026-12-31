import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Minimal

/-!
# Nonnegative relations among the surviving monomials

The index type may be restricted to those monomials surviving a reduction. The
displacement dimension is arbitrary. We first minimize the support, then divide
out the gcd. Subtracting a maximal multiple of a circuit, with denominators
cleared, gives a relation on strictly smaller support.
-/

namespace Turns.Circuit

open Finset

variable {ι κ : Type*} [Fintype ι]

/-- A zero-displacement combination of the columns of `u`. -/
def IsRelation (u : ι → κ → ℤ) (a : ι → ℕ) : Prop :=
  ∀ j, ∑ i, (a i : ℤ) * u i j = 0

/-- The indices of the monomials occurring in a combination. -/
def supp (a : ι → ℕ) : Finset ι := univ.filter fun i => a i ≠ 0

/-- A primitive combination has no nontrivial common factor. -/
def IsPrimitive (a : ι → ℕ) : Prop := univ.gcd a = 1

/-- Primitive nonzero relation of minimal support under inclusion. -/
def IsCircuit (u : ι → κ → ℤ) (a : ι → ℕ) : Prop :=
  IsRelation u a ∧ a ≠ 0 ∧ IsPrimitive a ∧
  ∀ c, IsRelation u c → c ≠ 0 → supp c ⊆ supp a → supp a ⊆ supp c

variable {u : ι → κ → ℤ} {a b : ι → ℕ}

@[simp] theorem mem_supp {i : ι} : i ∈ supp a ↔ a i ≠ 0 := by
  simp [supp]

theorem supp_subset_iff : supp a ⊆ supp b ↔ ∀ i, b i = 0 → a i = 0 := by
  simp only [Finset.subset_iff, mem_supp, ne_eq, not_imp_not]

private theorem normalize_relation (hb : IsRelation u b) (hb0 : b ≠ 0) :
    ∃ a, IsRelation u a ∧ a ≠ 0 ∧ IsPrimitive a ∧ supp a = supp b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hb0
  change b i ≠ 0 at hi
  have hpos : univ.gcd b ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨i, mem_univ i, hi⟩
  obtain ⟨a, hmul, hprim⟩ := Finset.extract_gcd b ⟨i, mem_univ i⟩
  have he : ∀ j, b j = univ.gcd b * a j := fun j => hmul j (mem_univ j)
  refine ⟨a, ?_, ?_, hprim, ?_⟩
  · intro j
    apply mul_left_cancel₀ (show (↑(univ.gcd b) : ℤ) ≠ 0 by exact_mod_cast hpos)
    rw [mul_zero, Finset.mul_sum]
    have ht := hb j
    simp_rw [he, Nat.cast_mul, mul_assoc] at ht
    exact ht
  · intro h
    apply hi
    rw [he, h]
    exact mul_zero _
  · ext j
    simp only [mem_supp, he j, ne_eq, mul_eq_zero, hpos, false_or]

/-- Every nonzero nonnegative relation contains a circuit in its support. -/
theorem exists_circuit (hb : IsRelation u b) (hb0 : b ≠ 0) :
    ∃ a, IsCircuit u a ∧ ∀ i, b i = 0 → a i = 0 := by
  let P := fun c => IsRelation u c ∧ c ≠ 0 ∧ supp c ⊆ supp b
  obtain ⟨c, ⟨hc, hc0, hcb⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT P supp ⟨b, hb, hb0, Subset.rfl⟩
  obtain ⟨a, ha, ha0, hprim, hs⟩ := normalize_relation hc hc0
  refine ⟨a, ⟨ha, ha0, hprim, ?_⟩, supp_subset_iff.mp (hs ▸ hcb)⟩
  intro d hd hd0 hda
  rw [hs] at hda ⊢
  exact hmin ⟨hd, hd0, hda.trans hcb⟩ hda

/-- Project `b` to the boundary of the nonnegative cone along `a`.
The new relation omits a coordinate of `a`, and has strictly smaller support
than `b`. Both multipliers are positive integers. -/
theorem subtract_relation (ha : IsRelation u a) (ha0 : a ≠ 0)
    (hb : IsRelation u b) (hs : supp a ⊆ supp b) :
    ∃ (d k : ℕ) (r : ι → ℕ), d ≠ 0 ∧ k ≠ 0 ∧ IsRelation u r ∧
      supp r ⊂ supp b ∧ ¬ supp a ⊆ supp r ∧ ∀ i, d * b i = k * a i + r i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  obtain ⟨j, hj, hmin⟩ := (supp a).exists_min_image
    (fun l => (b l : ℚ) / a l) ⟨i, mem_supp.mpr hi⟩
  have haj := mem_supp.mp hj
  have hbj := mem_supp.mp (hs hj)
  have hle (l : ι) : b j * a l ≤ a j * b l := by
    by_cases hl : a l = 0
    · simp [hl]
    have h := (div_le_div_iff₀
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero haj) : 0 < (a j : ℚ))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hl) : 0 < (a l : ℚ))).mp
      (hmin l (mem_supp.mpr hl))
    rw [mul_comm (a j)]
    exact_mod_cast h
  let r := fun l => a j * b l - b j * a l
  have hrj : j ∉ supp r := by simp [r, mul_comm]
  have hr : supp r ⊆ supp b := supp_subset_iff.mpr fun l hl => by simp [r, hl]
  refine ⟨a j, b j, r, haj, hbj, ?_, ⟨hr, fun h => hrj (h (hs hj))⟩, fun h => hrj (h hj),
    fun l => (Nat.add_sub_of_le (hle l)).symm⟩
  intro m
  change ∑ l, ((a j * b l - b j * a l : ℕ) : ℤ) * u l m = 0
  simp_rw [Nat.cast_sub (hle _), Nat.cast_mul, sub_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb m, ha m]
  simp

/-- Clearing a rational multiple of a primitive vector recovers a natural
multiple. In fact the multiplier is precisely the gcd of the target. -/
theorem IsPrimitive.multiple (hprim : IsPrimitive a) {d k : ℕ} (hd : d ≠ 0)
    (he : ∀ i, d * b i = k * a i) : b = fun i => univ.gcd b * a i := by
  have hg := Finset.gcd_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => he i)
  unfold IsPrimitive at hprim
  rw [Finset.gcd_mul_left, Finset.gcd_mul_left, normalize_eq, normalize_eq, hprim, mul_one] at hg
  funext i
  exact mul_left_cancel₀ hd (by rw [he, ← mul_assoc, hg])

/-- Uniqueness only needs to hold among the circuits contained in the
particular relation under consideration. -/
theorem multiple_of_unique_subcircuit (ha : IsCircuit u a)
    (hu : ∀ c, IsCircuit u c → supp c ⊆ supp b → c = a) (hb : IsRelation u b) :
    ∃ k : ℕ, b = fun i => k * a i := by
  by_cases hb0 : b = 0
  · exact ⟨0, by funext i; simp [hb0]⟩
  have hsub : ∀ {c}, IsRelation u c → c ≠ 0 → supp c ⊆ supp b → supp a ⊆ supp c := by
    intro c hc hc0 hcb
    obtain ⟨e, he, hs⟩ := exists_circuit hc hc0
    have hec := supp_subset_iff.mpr hs
    rwa [← hu e he (hec.trans hcb)]
  obtain ⟨d, k, r, hd, _, hr, hlt, hns, he⟩ :=
    subtract_relation ha.1 ha.2.1 hb (hsub hb hb0 Subset.rfl)
  have hr0 : r = 0 := by_contra fun h => hns (hsub hr h hlt.1)
  refine ⟨univ.gcd b, ha.2.2.1.multiple (k := k) hd fun i => ?_⟩
  simpa only [hr0, Pi.zero_apply, add_zero] using he i

/-- If exactly one circuit survives reduction, then every surviving
nonnegative integer relation is a repeat of this circuit. -/
theorem unique_circuit_multiple (ha : IsCircuit u a)
    (hu : ∀ c, IsCircuit u c → c = a) (hb : IsRelation u b) :
    ∃ k : ℕ, b = fun i => k * a i :=
  multiple_of_unique_subcircuit ha (fun c hc _ => hu c hc) hb

end Turns.Circuit
