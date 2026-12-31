import Turns.CircuitCone
import Turns.CircuitExpansion
import Turns.CircuitPole

/-!
# Return degrees and coefficients

Given the Laurent monomials of a lift, absence of a circuit forces every
positive-degree constant term of the logarithm to vanish. For a single
circuit the entire logarithm is determined by its primitive relation.
-/

open Finset PowerSeries

namespace Turns.Circuit

variable {ι κ K : Type*} [Fintype ι] {d : ι → ℕ} {u : ι → κ → ℤ}
    {a : ι → ℕ}

/-- The degree in the series parameter of a product with multiplicities `a`. -/
def returnDegree (d a : ι → ℕ) : ℕ := ∑ i, a i * d i

theorem returnDegree_pos (hd : ∀ i, 0 < d i) (ha : a ≠ 0) :
    0 < returnDegree d a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i,
    Nat.mul_pos (Nat.pos_of_ne_zero hi) (hd i)⟩

theorem returnDegree_multiple (d a : ι → ℕ) (k : ℕ) :
    returnDegree d (fun i => k * a i) = k * returnDegree d a := by
  simp only [returnDegree, mul_assoc, Finset.mul_sum]

theorem IsRelation.multiple (ha : IsRelation u a) (k : ℕ) :
    IsRelation u (fun i => k * a i) := by
  intro j
  simp only [Nat.cast_mul, mul_assoc, ← Finset.mul_sum, ha j, mul_zero]

variable [Field K] [Algebra ℚ K]

/-- One nonzero positive-degree coefficient suffices to produce a circuit. -/
theorem exists_circuit_of_ctLog_ne_zero {c : ι → K} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : 0 < m) (h : ctLog d u c m ≠ 0) : ∃ a, IsCircuit u a := by
  by_contra hnone
  refine h (ctLog_zero_of_no_relation c hd m fun b hb hrel => ?_)
  have hb' : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  obtain ⟨a, ha, _⟩ := exists_circuit (u := u) hrel hb'
  exact hnone ⟨a, ha⟩

/-- In the unique-circuit case the logarithm is supported on multiples of
the return degree. -/
theorem ctLog_eq_zero_of_not_dvd (c : ι → K) (hd : ∀ i, 0 < d i)
    (ha : IsCircuit u a) (hu : ∀ b, IsCircuit u b → b = a)
    {m : ℕ} (hm : ¬ returnDegree d a ∣ m) : ctLog d u c m = 0 := by
  refine ctLog_zero_of_no_relation c hd m fun b hb hrel => ?_
  obtain ⟨k, rfl⟩ := unique_circuit_multiple ha hu hrel
  exact hm ⟨k, hb.symm.trans ((returnDegree_multiple d a k).trans (mul_comm _ _))⟩

/-- Exact coefficient formula at a multiple of the return degree, obtained
by extracting the unique contributing multinomial from the Laurent logarithm. -/
theorem ctLog_single_circuit (c : ι → K) (hd : ∀ i, 0 < d i)
    (ha : IsCircuit u a) (hu : ∀ b, IsCircuit u b → b = a)
    (k : ℕ) (hk : 0 < k) :
    ctLog d u c (k * returnDegree d a) =
      -algebraMap ℚ K (B a k / (k : ℚ)) * (∏ i, c i ^ a i) ^ k := by
  have hd' := returnDegree_pos hd ha.2.1
  have h (b : ι → ℕ) : (returnDegree d b = k * returnDegree d a ∧ IsRelation u b) ↔
      b = fun i => k * a i := by
    constructor
    · rintro ⟨hdeg, hrel⟩
      obtain ⟨l, rfl⟩ := unique_circuit_multiple ha hu hrel
      rw [returnDegree_multiple] at hdeg
      rw [mul_right_cancel₀ hd'.ne' hdeg]
    · rintro rfl
      exact ⟨returnDegree_multiple _ _ _, ha.1.multiple k⟩
  rw [ctLog_unique c hd (fun i => k * a i) _ (Nat.mul_pos hk hd') h,
    ← Finset.mul_sum, B, map_div₀, map_div₀, map_natCast, map_natCast, map_natCast,
    Nat.cast_mul, mul_comm (k : K), div_mul_eq_div_div, ← Finset.prod_pow]
  simp only [pow_mul']

/-- The lifted reduced norm has the given Laurent logarithm and is one
modulo `p`. Then every surviving circuit has a distinct companion. It is
enough to know the coefficients of the logarithms, independent of the
construction of the lift. -/
theorem second_circuit {p : ℕ} [Fact p.Prime] {O : Subring K} (hO : IntegralAt p O)
    {N : K⟦X⟧} (hN : OneMod p O N)
    {c : ι → K} (hc : ∀ i, c i ≠ 0 ∧ (c i)⁻¹ ∈ O)
    (hd : ∀ i, 0 < d i) (hlog : ∀ m, coeff m (logOf N) = ctLog d u c m)
    (ha : IsCircuit u a) : ∃ b, IsCircuit u b ∧ b ≠ a := by
  by_contra! hu
  have hc₀ : ∏ i, c i ^ a i ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc i).1
  have hi : (∏ i, c i ^ a i)⁻¹ ∈ O := by
    rw [← prod_inv_distrib]
    exact O.prod_mem fun i _ => by rw [← inv_pow]; exact O.pow_mem (hc i).2 _
  refine single_circuit_obstruction ha.2.1 hO hc₀ hi hN (returnDegree d a) fun j => ?_
  rw [hlog, ctLog_single_circuit c hd ha hu (p ^ j) (pow_pos (Fact.out : p.Prime).pos _)]

/-- A parity constraint on monomial degrees and displacements passes to
all zero-displacement relations, including every primitive return. -/
theorem even_returnDegree [Fintype κ]
    (h : ∀ i, (2 : ℤ) ∣ (d i : ℤ) - ∑ j, u i j)
    (ha : IsRelation u a) : Even (returnDegree d a) := by
  have hsum : (2 : ℤ) ∣ ∑ i, (a i : ℤ) * ((d i : ℤ) - ∑ j, u i j) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  simp only [mul_sub, sum_sub_distrib, Finset.mul_sum] at hsum
  rw [Finset.sum_comm (f := fun i j => (a i : ℤ) * u i j),
    Finset.sum_eq_zero (fun j _ => ha j), sub_zero] at hsum
  rw [even_iff_two_dvd]
  unfold returnDegree
  exact_mod_cast hsum

end Turns.Circuit
