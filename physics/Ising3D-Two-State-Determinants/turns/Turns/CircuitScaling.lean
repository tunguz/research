import Turns.CircuitCone
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Existence of an optimal gauge

Fourier–Motzkin elimination over an arbitrary ordered field, for integer
displacement vectors. Combining a lower and an upper bound requires only
nonnegative integer row operations. Thus testing integer relations suffices,
and rational valuations yield a rational solution directly.
-/

namespace Turns.Circuit

open Finset

variable {ι κ ρ K : Type*} [Fintype ι] [Fintype ρ] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem between_bounds (p q : ι → Prop) (l r : ι → K)
    (h : ∀ i j, p i → q j → l i ≤ r j) :
    ∃ y : K, (∀ i, p i → l i ≤ y) ∧ (∀ i, q i → y ≤ r i) := by
  classical
  by_cases hp : ∃ i, p i
  · obtain ⟨i, hi⟩ := hp
    obtain ⟨t, ht, hm⟩ := (univ.filter p).exists_max_image l
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact ⟨l t, fun j hj => hm j (mem_filter.mpr ⟨mem_univ _, hj⟩),
      fun j => h t j (mem_filter.mp ht).2⟩
  have hl : ∀ y, ∀ i, p i → l i ≤ y := fun _ i hi => (hp ⟨i, hi⟩).elim
  by_cases hq : ∃ i, q i
  · obtain ⟨i, hi⟩ := hq
    obtain ⟨t, _, hm⟩ := (univ.filter q).exists_min_image r
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact ⟨r t, hl _, fun j hj => hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  exact ⟨0, hl _, fun j hj => (hq ⟨j, hj⟩).elim⟩

private theorem one_variable (z : ι → ℤ) (w : ι → K)
    (hz : ∀ i, z i = 0 → 0 ≤ w i)
    (hp : ∀ i j, 0 < z i → z j < 0 → 0 ≤ -(z j : K) * w i + (z i : K) * w j) :
    ∃ y : K, ∀ i, 0 ≤ w i + (z i : K) * y := by
  have pos (i : ι) (hi : 0 < z i) : 0 < (z i : K) := by exact_mod_cast hi
  have neg (i : ι) (hi : z i < 0) : 0 < -(z i : K) := by
    apply neg_pos.mpr
    exact_mod_cast hi
  obtain ⟨y, hl, hr⟩ := between_bounds (fun i => 0 < z i) (fun i => z i < 0)
    (fun i => -w i / z i) (fun i => w i / -(z i : K)) (by
      intro i j hi hj
      rw [div_le_div_iff₀ (pos i hi) (neg j hj), neg_mul, neg_le_iff_add_nonneg',
        mul_comm (w i), mul_comm (w j)]
      exact hp i j hi hj)
  refine ⟨y, fun i => ?_⟩
  rcases lt_trichotomy 0 (z i) with hi | hi | hi
  · rw [mul_comm _ y, ← neg_le_iff_add_nonneg']
    exact (div_le_iff₀ (pos i hi)).mp (hl i hi)
  · simpa [hi.symm] using hz i hi.symm
  · have hy := (le_div_iff₀ (neg i hi)).mp (hr i hi)
    rwa [mul_neg, neg_le_iff_add_nonneg, mul_comm y] at hy

private theorem combine_rows {R : Type*} [CommRing R] (c : ρ → ι → ℕ) (b : ρ → ℕ) (v : ι → R) :
    (∑ i, (↑(∑ t, b t * c t i) : R) * v i) =
    ∑ t, (b t : R) * ∑ i, (c t i : R) * v i := by
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval_combination (S : Finset κ) (u : ι → κ → ℤ)
    (v : ι → K) (x : κ → K) (c : ι → ℕ) :
    weight v c + ∑ j ∈ S, (↑(∑ i, (c i : ℤ) * u i j) : K) * x j =
    weight (fun i => v i + ∑ j ∈ S, (u i j : K) * x j) c := by
  simp only [weight, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_add,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm (s := S)]

private abbrev Rows (z : ι → ℤ) :=
  {i // z i = 0} ⊕ ({i // 0 < z i} × {i // z i < 0})

private def coeff [DecidableEq ι] (z : ι → ℤ) : Rows z → ι → ℕ
  | .inl i => Pi.single i.val 1
  | .inr (i, j) => Pi.single i.val (-z j.val).toNat + Pi.single j.val (z i.val).toNat

private theorem single_row [DecidableEq ι] {R : Type*} [CommRing R] (v : ι → R) (i : ι) (m : ℕ) :
    (∑ k, ((Pi.single i m : ι → ℕ) k : R) * v k) = (m : R) * v i := by
  simp [Pi.single_apply, ite_mul]

private theorem pair_row [DecidableEq ι] {R : Type*} [CommRing R] (v : ι → R)
    (z : ι → ℤ) (i : {i // 0 < z i}) (j : {i // z i < 0}) :
    (∑ k, (coeff z (.inr (i, j)) k : R) * v k) =
      -(z j.val : R) * v i.val + (z i.val : R) * v j.val := by
  have hcast (m : ℤ) (hm : 0 ≤ m) : (m.toNat : R) = (m : R) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
  simp only [coeff, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib, single_row,
    hcast _ i.property.le, hcast _ (neg_nonneg.mpr j.property.le), Int.cast_neg]

private theorem eliminate (S : Finset κ) (u : ι → κ → ℤ) (v : ι → K)
    (h : ∀ a : ι → ℕ, (∀ j ∈ S, ∑ i, (a i : ℤ) * u i j = 0) → 0 ≤ weight v a) :
    ∃ x : κ → K, ∀ i, 0 ≤ v i + ∑ j ∈ S, (u i j : K) * x j := by
  classical
  induction S using Finset.induction_on generalizing ι with
  | empty =>
    refine ⟨0, fun i => ?_⟩
    have hi := h (Pi.single i 1) (by simp)
    simpa only [weight, single_row, Nat.cast_one, one_mul, sum_empty, add_zero] using hi
  | @insert j S hj ih =>
    let z := fun i => u i j
    let c := coeff z
    let u' := fun t l => ∑ i, (c t i : ℤ) * u i l
    let v' := fun t => weight v (c t)
    have hz (t : Rows z) : u' t j = 0 := by
      change ∑ i, (coeff z t i : ℤ) * z i = 0
      rcases t with i | ⟨i, k⟩
      · simp only [coeff, single_row, i.property, mul_zero]
      · rw [pair_row, Int.cast_id, Int.cast_id, neg_mul, mul_comm (z k.val), neg_add_cancel]
    have h' : ∀ b : Rows z → ℕ, (∀ l ∈ S, ∑ t, (b t : ℤ) * u' t l = 0) → 0 ≤ weight v' b := by
      intro b hb
      let a := fun i => ∑ t, b t * c t i
      have ha (l : κ) (hl : l ∈ insert j S) : ∑ i, (a i : ℤ) * u i l = 0 := by
        rw [show a = (fun i => ∑ t, b t * c t i) from rfl, combine_rows c b (fun i => u i l)]
        change ∑ t, (b t : ℤ) * u' t l = 0
        rcases mem_insert.mp hl with rfl | hl
        · simp [hz]
        · exact hb l hl
      have hv := h a ha
      unfold weight a at hv
      rw [combine_rows c b v] at hv
      exact hv
    obtain ⟨x, hx⟩ := ih u' v' h'
    let w := fun i => v i + ∑ l ∈ S, (u i l : K) * x l
    have hw (t : Rows z) : 0 ≤ weight w (c t) := by
      unfold w
      rw [← eval_combination]
      exact hx t
    obtain ⟨y, hy⟩ := one_variable z w (by
      intro i hi
      simpa only [weight, c, coeff, single_row, Nat.cast_one, one_mul] using hw (.inl ⟨i, hi⟩))
      (by
        intro i k hi hk
        simpa only [weight, c, pair_row] using hw (.inr (⟨i, hi⟩, ⟨k, hk⟩)))
    refine ⟨Function.update x j y, fun i => ?_⟩
    have hs : (∑ l ∈ S, (u i l : K) * Function.update x j y l) =
        ∑ l ∈ S, (u i l : K) * x l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hl))]
    rw [Finset.sum_insert hj, Function.update_self, hs, add_comm ((u i j : K) * y),
      ← add_assoc]
    exact hy i

variable [Fintype κ] {u : ι → κ → ℤ} {n : ι → ℕ} {v : ι → K} {s : K}

/-- The linear alternative for the monomial inequalities. Every obstruction
to making all coefficients integral by a Laurent gauge contains a circuit
with negative weight. -/
theorem gauge_feasible_iff (u : ι → κ → ℤ) (v : ι → K) :
    (∃ x, ∀ i, 0 ≤ gauge u v x i) ↔ ∀ a, IsCircuit u a → 0 ≤ weight v a := by
  constructor
  · rintro ⟨x, hx⟩ a ha
    rw [← weight_gauge v x ha.1]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i))
  · intro hc
    exact eliminate univ u v (fun a h => (check_circuits v).mp hc a fun j => h j (mem_univ _))

/-- A scale is feasible exactly when it dominates the circuit slopes.
Taking `K = ℚ` gives a rational solution for rational data. -/
theorem scale_feasible_iff (u : ι → κ → ℤ) (v : ι → K) (s : K) (hn : ∀ i, 0 < n i) :
    (∃ x, ∀ i, 0 ≤ slack u v n s x i) ↔ ∀ a, IsCircuit u a → slope v n a ≤ s := by
  let w : ι → K := fun i => v i + (n i : K) * s
  have hsl (x : κ → K) (i : ι) : slack u v n s x i = gauge u w x i := by
    simp only [slack, gauge, w, add_right_comm]
  simp_rw [hsl]
  rw [gauge_feasible_iff]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [slope_le_iff v s 0 hn ha.1 ha.2.1]
  have he : slack u v n s 0 = w := by ext i; simp [hsl, gauge]
  rw [he]

/-- With a nonzero relation, a least feasible scale is attained at a circuit.
The gauge below witnesses feasibility at the maximum itself. -/
theorem exists_optimal_scaling (v : ι → K) (hn : ∀ i, 0 < n i)
    {b : ι → ℕ} (hb : IsRelation u b) (hb0 : b ≠ 0) :
    ∃ a, IsCircuit u a ∧ (∃ x, ∀ i, 0 ≤ slack u v n (slope v n a) x i) ∧
      ∀ s x, (∀ i, 0 ≤ slack u v n s x i) → slope v n a ≤ s := by
  obtain ⟨a, ha, hm⟩ := exists_max_slope v n hb hb0
  exact ⟨a, ha, (scale_feasible_iff u v _ hn).mpr hm,
    fun s x hx => (scale_feasible_iff u v s hn).mp ⟨x, hx⟩ a ha⟩

/-- A unique extremal circuit forces all surviving relations to be its
multiples, with no change of index type. -/
theorem unique_max_multiple {x : κ → K} {a b : ι → ℕ}
    (hn : ∀ i, 0 < n i) (hf : ∀ i, 0 ≤ slack u v n s x i)
    (ha : IsCircuit u a) (hm : ∀ c, IsCircuit u c → slope v n c = s → c = a)
    (hb : IsRelation u b) (hs : ∀ i ∈ supp b, slack u v n s x i = 0) :
    ∃ k : ℕ, b = fun i => k * a i := by
  refine multiple_of_unique_subcircuit ha (fun c hc hcb => hm c hc ?_) hb
  exact (slope_eq_iff_survives hn hf hc.1 hc.2.1).mpr fun i hi => hs i (hcb hi)

end Turns.Circuit
