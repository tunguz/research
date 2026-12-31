import Turns.CircuitRelations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Circuit inequalities and scaling

A decomposition with integer multiplicities, after multiplying by a common
denominator, proves that checking all circuit inequalities suffices. A Laurent
gauge cancels against every zero displacement relation. At any feasible scale
the relations attaining that scale use only surviving monomials, and conversely.
-/

namespace Turns.Circuit

open Finset

variable {ι κ : Type*} [Fintype ι] {u : ι → κ → ℤ} {a b : ι → ℕ}

/-- Every nonnegative integer relation is a nonnegative rational combination
of circuits on its support, expressed here by clearing all denominators. -/
theorem circuit_decomposition (hb : IsRelation u b) :
    ∃ (d : ℕ) (L : List (ι → ℕ)), d ≠ 0 ∧
      (∀ a ∈ L, IsCircuit u a ∧ supp a ⊆ supp b) ∧ d • b = L.sum := by
  induction h : supp b using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    subst s
    by_cases hb0 : b = 0
    · exact ⟨1, [], one_ne_zero, by simp, by simp [hb0]⟩
    obtain ⟨a, ha, hsub⟩ := exists_circuit hb hb0
    have hs := supp_subset_iff.mpr hsub
    obtain ⟨d, k, r, hd, _, hr, hlt, _, he⟩ := subtract_relation ha.1 ha.2.1 hb hs
    obtain ⟨e, L, he0, hL, hsum⟩ := ih (supp r) hlt hr rfl
    refine ⟨e * d, List.replicate (e * k) a ++ L, mul_ne_zero he0 hd, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hca | hcl
      · obtain rfl := (List.mem_replicate.mp hca).2
        exact ⟨ha, hs⟩
      · exact ⟨(hL c hcl).1, (hL c hcl).2.trans hlt.1⟩
    · rw [List.sum_append, List.sum_replicate, ← hsum]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_id, mul_assoc, he, mul_add]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Sum of the valuations of a collection of monomials with multiplicities. -/
def weight (v : ι → K) (a : ι → ℕ) : K := ∑ i, (a i : K) * v i

/-- Testing a weighted inequality on every nonnegative integer relation
is equivalent to testing it only on circuits. -/
theorem check_circuits (v : ι → K) :
    (∀ a, IsCircuit u a → 0 ≤ weight v a) ↔
    (∀ b, IsRelation u b → 0 ≤ weight v b) := by
  refine ⟨?_, fun h a ha => h a ha.1⟩
  intro h b hb
  obtain ⟨d, L, hd, hL, he⟩ := circuit_decomposition hb
  have hsum : 0 ≤ weight v L.sum := by
    clear he
    induction L with
    | nil => simp [weight]
    | cons c L ih =>
      rw [List.sum_cons]
      have hadd : weight v (c + L.sum) = weight v c + weight v L.sum := by
        simp only [weight, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [hadd]
      exact add_nonneg (h c (hL c List.mem_cons_self).1)
        (ih fun a ha => hL a (List.mem_cons_of_mem _ ha))
  have hscale : weight v (d • b) = (d : K) * weight v b := by
    simp only [weight, Pi.smul_apply, nsmul_eq_mul, Nat.cast_id, Nat.cast_mul, mul_assoc,
      Finset.mul_sum]
  rw [← he, hscale] at hsum
  exact (mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))).mp hsum

/-- Two circuits with comparable supports coincide. -/
theorem circuit_eq_of_subset (ha : IsCircuit u a) (hb : IsCircuit u b)
    (hs : supp a ⊆ supp b) : a = b := by
  obtain ⟨d, k, r, hd, _, hr, hlt, _, he⟩ := subtract_relation ha.1 ha.2.1 hb.1 hs
  have hr0 : r = 0 := by_contra fun h => hlt.2 (hb.2.2.2 r hr h hlt.1)
  have h := ha.2.2.1.multiple (b := b) (k := k) hd fun i => by
    simpa only [hr0, Pi.zero_apply, add_zero] using he i
  have hg : univ.gcd b = 1 := hb.2.2.1
  simpa [hg] using h.symm

/-- There are finitely many circuits, since their supports distinguish them. -/
theorem finite_circuits (u : ι → κ → ℤ) : Finite {a // IsCircuit u a} := by
  classical
  refine Finite.of_injective (fun a : {a // IsCircuit u a} => supp a.val) ?_
  intro a b hab
  exact Subtype.ext (circuit_eq_of_subset a.property b.property (le_of_eq hab))

/-- The candidate lower bound on the scale from a single relation. -/
def slope (v : ι → K) (n : ι → ℕ) (a : ι → ℕ) : K :=
  -weight v a / weight (fun i => (n i : K)) a

omit [IsStrictOrderedRing K] in
/-- A nonzero relation suffices for the maximum in the definition of β to exist. -/
theorem exists_max_slope (v : ι → K) (n : ι → ℕ) (hb : IsRelation u b) (hb0 : b ≠ 0) :
    ∃ a, IsCircuit u a ∧ ∀ c, IsCircuit u c → slope v n c ≤ slope v n a := by
  let := finite_circuits u
  let := Fintype.ofFinite {a // IsCircuit u a}
  obtain ⟨a, ha, _⟩ := exists_circuit hb hb0
  obtain ⟨c, _, hc⟩ := univ.exists_max_image (fun c : {a // IsCircuit u a} => slope v n c.val)
    ⟨⟨a, ha⟩, mem_univ _⟩
  exact ⟨c.val, c.property, fun b hb => hc ⟨b, hb⟩ (mem_univ _)⟩

theorem degree_pos {n : ι → ℕ} (hn : ∀ i, 0 < n i) (ha : a ≠ 0) :
    0 < weight (fun i => (n i : K)) a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ⟨i, mem_univ i, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) (Nat.cast_pos.mpr (hn i))⟩

variable [Fintype κ]

/-- Valuations after a Laurent gauge. -/
def gauge (u : ι → κ → ℤ) (v : ι → K) (x : κ → K) (i : ι) : K :=
  v i + ∑ j, (u i j : K) * x j

theorem weight_gauge (v : ι → K) (x : κ → K) (ha : IsRelation u a) :
    weight (gauge u v x) a = weight v a := by
  simp only [weight, gauge, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i j => (a i : K) * (u i j * x j))]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun j _ => ?_)
  have h := congrArg (Int.cast : ℤ → K) (ha j)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at h
  simp_rw [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

theorem slope_gauge (v : ι → K) (n : ι → ℕ) (x : κ → K) (ha : IsRelation u a) :
    slope (gauge u v x) n a = slope v n a := by rw [slope, weight_gauge v x ha, slope]

/-- Valuations after a Laurent gauge of valuation `x` and substitution of
a uniform scale of valuation `s` in the series parameter. -/
def slack (u : ι → κ → ℤ) (v : ι → K) (n : ι → ℕ) (s : K) (x : κ → K) (i : ι) : K :=
  gauge u v x i + (n i : K) * s

theorem weight_slack (v : ι → K) (n : ι → ℕ) (s : K) (x : κ → K) (ha : IsRelation u a) :
    weight (slack u v n s x) a = weight v a + s * weight (fun i => (n i : K)) a := by
  rw [mul_comm s, ← weight_gauge v x ha]
  simp only [weight, slack, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

theorem slope_le_iff {n : ι → ℕ} (v : ι → K) (s : K) (x : κ → K)
    (hn : ∀ i, 0 < n i) (ha : IsRelation u a) (ha0 : a ≠ 0) :
    slope v n a ≤ s ↔ 0 ≤ weight (slack u v n s x) a := by
  rw [slope, div_le_iff₀ (degree_pos hn ha0), neg_le_iff_add_nonneg', weight_slack v n s x ha]

/-- The largest circuit slope is an upper bound for every relation slope. -/
theorem slope_bound {n : ι → ℕ} {v : ι → K} {s : K} (hn : ∀ i, 0 < n i)
    (h : ∀ c, IsCircuit u c → slope v n c ≤ s) (ha : IsRelation u a) (ha0 : a ≠ 0) :
    slope v n a ≤ s := by
  rw [slope_le_iff v s 0 hn ha ha0]
  exact (check_circuits _).mp (fun c hc =>
    (slope_le_iff v s 0 hn hc.1 hc.2.1).mp (h c hc)) a ha

/-- At a feasible scale, attaining that scale is equivalent to using
only surviving monomials (those whose slack is zero). -/
theorem slope_eq_iff_survives {n : ι → ℕ} {v : ι → K} {s : K} {x : κ → K}
    (hn : ∀ i, 0 < n i) (hf : ∀ i, 0 ≤ slack u v n s x i)
    (ha : IsRelation u a) (ha0 : a ≠ 0) :
    slope v n a = s ↔ ∀ i ∈ supp a, slack u v n s x i = 0 := by
  rw [slope, div_eq_iff (degree_pos hn ha0).ne', neg_eq_iff_add_eq_zero,
    ← weight_slack v n s x ha, weight, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf i))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (mem_univ i))).resolve_left (Nat.cast_ne_zero.mpr (mem_supp.mp hi))
  · intro h i _
    by_cases hi : a i = 0
    · simp [hi]
    · rw [h i (mem_supp.mpr hi), mul_zero]

end Turns.Circuit
