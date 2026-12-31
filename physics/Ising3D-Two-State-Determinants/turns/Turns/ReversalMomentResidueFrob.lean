import Turns.ReversalMomentResidueShape
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.IntervalCases

/-!
# Frobenius projection on phase and order

For powers N of three the outer two Laurent coefficients suffice. When
the prefactor is supported in phase degree strictly below N, only the
constant term survives.
-/

noncomputable section
namespace Turns.LastPole
open scoped LaurentPolynomial PowerSeries
open PowerSeries

variable {K : Type*} [Field K] [CharP K 3]

local instance phaseCharP : CharP (Phase K) 3 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero,
      CharP.cast_eq_zero_iff K 3]

theorem phase_pow (P : Phase K) (t : ℕ) (i : ℤ) :
    (P ^ 3^t).coeff ((↑(3^t : ℕ) : ℤ) * i) = P.coeff i ^ 3^t := by

  have hi : (↑(3^t : ℕ) : ℤ) ≠ 0 := by positivity
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [add_pow_char_pow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
  | single j r =>
    simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      nsmul_eq_mul, mul_right_inj' hi]
    split <;> simp

theorem phase_zero (P : Phase K) (t : ℕ) (i : ℤ)
    (hi : ¬ (↑(3^t : ℕ) : ℤ) ∣ i) : (P ^ 3^t).coeff i = 0 := by

  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [add_pow_char_pow, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, add_zero]
  | single j r =>
    rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, nsmul_eq_mul, ite_eq_right (fun h => hi ⟨j,h.symm⟩)]

theorem zpow (P : (Phase K)⟦X⟧) (t i : ℕ) :
    coeff (3^t * i) (P ^ 3^t) = (coeff i P)^3^t := by
  rw [← map_iterateFrobenius_expand 3 (by decide), coeff_map, coeff_expand_mul,
    iterateFrobenius_def]

theorem zzero (P : (Phase K)⟦X⟧) (t i : ℕ) (hi : ¬ 3^t ∣ i) :
    coeff i (P ^ 3^t) = 0 := by
  rw [← map_iterateFrobenius_expand 3 (by decide), coeff_map,
    coeff_expand_of_not_dvd _ _ _ hi, map_zero]

/-- Sum of coefficients at the two first phase frequencies. -/
def side (P : Phase K) := P.coeff (-1) + P.coeff 1

theorem product_ct (P Q : Phase K) (t : ℕ) (r : K)
    (hp : ∀ j : ℤ, 3^t < j.natAbs → P.coeff j = 0)
    (he : ∀ j : ℤ, j.natAbs = 3^t → P.coeff j = r) :
    (P * Q ^ 3^t).coeff 0 = P.coeff 0 * Q.coeff 0 ^ 3^t + r * side Q ^ 3^t := by
  let N : ℤ := ↑(3^t : ℕ)
  have hN : N > 0 := by unfold N; positivity
  have hN' : N.natAbs = 3^t := by simp [N]
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  have hs : ∑ i ∈ P.coeff.support, P.coeff i * (Q ^ 3^t).coeff (-i + 0) =
      ∑ i ∈ ({0,N,-N} : Finset ℤ), P.coeff i * (Q ^ 3^t).coeff (-i + 0) := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro j hj hn
      have hj' := Finsupp.mem_support_iff.mp hj
      have hw : j.natAbs ≤ 3^t := le_of_not_gt fun h => hj' (hp j h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      have hd : ¬ N ∣ -j + 0 := by
        intro hd
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        omega
      rw [phase_zero Q t _ hd, mul_zero]
    · intro j _ hj
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
    · intros; rfl
  rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  have h₀ := phase_pow Q t 0
  have h₁ := phase_pow Q t 1
  have h₂ := phase_pow Q t (-1)
  rw [mul_zero] at h₀
  rw [mul_one] at h₁
  rw [mul_neg, mul_one] at h₂
  simp only [neg_zero, add_zero, neg_neg, he _ hN', he _ (show (-N).natAbs = 3^t by omega),
    h₀, show (Q ^ 3^t).coeff N = _ from h₁, show (Q ^ 3^t).coeff (-N) = _ from h₂,
    side, add_pow_char_pow, mul_add]

theorem product_ct_small (P Q : Phase K) (t : ℕ)
    (hp : ∀ j : ℤ, 3^t ≤ j.natAbs → P.coeff j = 0) :
    (P * Q ^ 3^t).coeff 0 = P.coeff 0 * Q.coeff 0 ^ 3^t := by
  rw [product_ct P Q t 0 (fun j hj => hp j hj.le) (fun j hj => hp j hj.ge),
    zero_mul, add_zero]

theorem zprod (P G : (Phase K)⟦X⟧) (t i : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j ≤ i)
    (he : ∀ j ≤ i, j ∉ s → coeff j P = 0 ∨ ¬3^t ∣ i-j) :
    coeff i (P * G ^ (3^t)) = ∑ j ∈ s, coeff j P * coeff (i-j) (G ^ (3^t)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => coeff j P * coeff k (G ^ (3^t)))]
  symm
  refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs j hj))) ?_
  intro j hj hnj
  obtain hz | hz := he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hnj
  · rw [hz, zero_mul]
  · rw [zzero _ t _ hz, mul_zero]

theorem selected_terms (P G : (Phase K)⟦X⟧) (t L : ℕ) (hl : 2 ≤ L)
    (hp : ∀ i ≥ 3*(3^t), coeff i P = 0) (h₀ : coeff 0 P = 0) :
    coeff (L * (3^t)) (P * G ^ (3^t)) =
      coeff (3^t) P * coeff (L-1) G ^ (3^t) +
      coeff (2*3^t) P * coeff (L-2) G ^ (3^t) := by
  have hn : (3:ℕ)^t > 0 := by positivity
  have hs : ∀ j ∈ ({3^t,2*3^t} : Finset ℕ), j ≤ L * 3^t := by
    have := Nat.mul_le_mul_right (3^t) hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    intros; omega
  have he : ∀ j ≤ L * 3^t, j ∉ ({3^t,2*3^t} : Finset ℕ) →
      coeff j P = 0 ∨ ¬3^t ∣ L * 3^t - j := by
    intro j hj hne
    by_cases h : 3*3^t ≤ j
    · exact .inl (hp j h)
    by_cases hz : j = 0
    · exact .inl (hz ▸ h₀)
    right
    rw [Nat.dvd_sub_iff_right hj (dvd_mul_left _ _)]
    rintro ⟨k, hk⟩
    have hlt : k < 3 := by
      apply (Nat.mul_lt_mul_left hn).mp
      rw [← hk, mul_comm]; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hne
    interval_cases k <;> simp [mul_comm] at hk <;> omega
  rw [zprod _ _ _ _ _ hs he, Finset.sum_pair (by omega),
    show L * 3^t - 3^t = 3^t * (L-1) by rw [Nat.mul_sub, mul_one, mul_comm],
    show L * 3^t - 2 * 3^t = 3^t * (L-2) by rw [Nat.mul_sub, mul_comm, mul_comm _ 2],
    zpow, zpow]

end Turns.LastPole
