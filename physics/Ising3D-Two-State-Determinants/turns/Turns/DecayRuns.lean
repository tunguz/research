import Turns.Decay
import Mathlib.Tactic.Ring

/-!
# Rationality of one-axis run contributions

In §4 of `research/directional_turns/cyclic.md`, extracting the phase constant
term pairs the positive and negative run products coefficient by coefficient.
The two first-order run recurrences give a recurrence for their product.
This proves boundedness at infinity directly over the coefficient ring.
No distinctness of straight labels or division by their differences is needed.
-/

noncomputable section

namespace Turns.Decay

open PowerSeries

variable {R : Type*} [CommRing R]

/-- A positive-length run with weight a for each straight transition. -/
def run (a : R) : R⟦X⟧ :=
  X * invOfUnit (1 - C a * X) 1

/-- Run generating function for one sign on a single axis. -/
def runs (as : List R) : R⟦X⟧ :=
  (as.map run).prod

/-- The two signs must accumulate the same total displacement n.
The corresponding power of t is 2n, so the output variable is X = t². -/
def paired (as bs : List R) : R⟦X⟧ :=
  mk fun n ↦ coeff n (runs as) * coeff n (runs bs)

@[simp] theorem coeff_paired (as bs : List R) (n : ℕ) :
    coeff n (paired as bs) = coeff n (runs as) * coeff n (runs bs) :=
  coeff_mk _ _

theorem run_mul_denom (a : R) : run a * (1 - C a * X) = X := by
  rw [run, mul_assoc, invOfUnit_mul _ _ (by simp), mul_one]

theorem runs_cons (a : R) (as : List R) :
    runs (a :: as) = run a * runs as := by simp [runs]

theorem runs_succ (a : R) (as : List R) (n : ℕ) :
    coeff (n + 1) (runs (a :: as)) =
      a * coeff n (runs (a :: as)) + coeff n (runs as) := by
  have h : (1 - C a * X) * runs (a :: as) = X * runs as := by
    rw [runs_cons, ← mul_assoc, mul_comm _ (run a), run_mul_denom]
  have hc := congrArg (coeff (n + 1)) h
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
    coeff_succ_X_mul, sub_eq_iff_eq_add'] at hc
  exact hc

@[simp] theorem run_constant (a : R) : constantCoeff (run a) = 0 := by simp [run]

/-- A run with n + 1 steps makes exactly n straight transitions. -/
theorem run_coeff_succ (a : R) (n : ℕ) : coeff (n + 1) (run a) = a ^ n := by
  have hs (j : ℕ) : coeff (j + 1) (run a) =
      a * coeff j (run a) + coeff j (1 : R⟦X⟧) := by
    simpa [runs] using runs_succ a [] j
  induction n with
  | zero => rw [hs]; simp
  | succ n ih => rw [hs, ih, pow_succ']; simp [coeff_one]

/-- Shortening either or both lists leaves one additional geometric factor.
The identity is integral even for coincident, zero or nilpotent labels. -/
theorem paired_cons_cons (a b : R) (as bs : List R) :
    paired (a :: as) (b :: bs) = run (a * b) *
      (C a * paired (a :: as) bs + C b * paired as (b :: bs) + paired as bs) := by
  let u := C a * paired (a :: as) bs + C b * paired as (b :: bs) + paired as bs
  have h : (1 - C (a * b) * X) * paired (a :: as) (b :: bs) = X * u := by
    refine PowerSeries.ext fun n ↦ ?_
    cases n with
    | zero => simp [paired, runs, run]
    | succ n =>
      unfold u
      rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
        coeff_succ_X_mul, map_add, map_add, coeff_C_mul, coeff_C_mul]
      simp only [coeff_paired, runs_succ]
      ring
  have hu : IsUnit (1 - C (a * b) * X) := by
    rw [isUnit_iff_constantCoeff]
    simp
  apply hu.mul_left_cancel
  rw [h, ← mul_assoc, mul_comm _ (run _), run_mul_denom]

theorem paired_nil_left (bs : List R) :
    paired [] bs = C (constantCoeff (runs bs)) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n <;> simp [runs, coeff_one]

theorem paired_nil_right (as : List R) :
    paired as [] = C (constantCoeff (runs as)) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n <;> simp [runs, coeff_one]

theorem BoundedAtInfinity.constant (a : R) : BoundedAtInfinity (C a) :=
  ⟨Polynomial.C a, 1, by simp, by simp, by simp⟩

theorem run_bounded {a : R} (ha : IsUnit a) : BoundedAtInfinity (run a) := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (run a) 0]
    exact BoundedAtInfinity.zero
  refine ⟨Polynomial.X, 1 - Polynomial.C a * Polynomial.X, ?_, ?_, ?_⟩
  · simpa using run_mul_denom a
  · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt, Polynomial.natDegree_X,
      Polynomial.natDegree_C_mul_X _ ha.ne_zero]
    simp [Polynomial.natDegree_C_mul_X _ ha.ne_zero]
  · rw [Polynomial.leadingCoeff_sub_of_degree_lt', Polynomial.leadingCoeff_C_mul_X]
    · exact ha.neg
    · simp [Polynomial.degree_C_mul_X ha.ne_zero]

/-- The axis contribution is rational and bounded at infinity whenever all
the straight labels are units. The lengths of both lists are unrestricted. -/
theorem paired_bounded {as bs : List R}
    (ha : ∀ a ∈ as, IsUnit a) (hb : ∀ b ∈ bs, IsUnit b) :
    BoundedAtInfinity (paired as bs) := by
  induction as generalizing bs with
  | nil => rw [paired_nil_left]; exact .constant _
  | cons a as ia =>
    obtain ⟨ua, ha⟩ := List.forall_mem_cons.mp ha
    induction bs with
    | nil => rw [paired_nil_right]; exact .constant _
    | cons b bs ib =>
      obtain ⟨ub, hbs⟩ := List.forall_mem_cons.mp hb
      rw [paired_cons_cons]
      exact (run_bounded (ua.mul ub)).mul
        ((((BoundedAtInfinity.constant a).mul (ib hbs)).add
          ((BoundedAtInfinity.constant b).mul (ia ha hb))).add (ia ha hbs))


variable {ι α : Type*}

theorem BoundedAtInfinity.sum {s : Finset α} {G : α → R⟦X⟧}
    (h : ∀ j ∈ s, BoundedAtInfinity (G j)) :
    BoundedAtInfinity (∑ j ∈ s, G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem BoundedAtInfinity.prod {s : Finset ι} {G : ι → R⟦X⟧}
    (h : ∀ i ∈ s, BoundedAtInfinity (G i)) :
    BoundedAtInfinity (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← map_one (C (R := R))]; exact .constant _
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

variable [Fintype ι]

/-- Sum of the cycle contributions at a fixed order. Each cycle j has a
weight and one list of straight labels for each axis and sign. -/
def cycleSum (s : Finset α) (w : α → R) (A : α → ι → Bool → List R) : R⟦X⟧ :=
  ∑ j ∈ s, C (w j) * ∏ l, paired (A j l true) (A j l false)

theorem cycleSum_bounded {s : Finset α} {w : α → R} {A : α → ι → Bool → List R}
    (hA : ∀ j ∈ s, ∀ l b, ∀ a ∈ A j l b, IsUnit a) :
    BoundedAtInfinity (cycleSum s w A) := by
  refine BoundedAtInfinity.sum fun j hj ↦ (BoundedAtInfinity.constant _).mul ?_
  exact BoundedAtInfinity.prod fun l _ ↦ paired_bounded (hA j hj l true) (hA j hj l false)

/-- Section 4 from the cycle expansion. The weights include the scalar
clearing the initial denominators. Their uniform decay is the only bound
needed on the cycle sum, regardless of the numbers of axes, runs or cycles. -/
theorem zero_of_cycle_sums {I : Ideal R} [IsHausdorff I R] {f : R⟦X⟧}
    {s : ℕ → Finset α} {w : ℕ → α → R} {A : ℕ → α → ι → Bool → List R}
    (hA : ∀ i, ∀ j ∈ s i, ∀ l b, ∀ a ∈ A i j l b, IsUnit a)
    (hw : ∀ d : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ∈ s i, w i j ∈ I ^ d)
    (hf : ∀ n, HasAdicSum I (fun i ↦ coeff n (cycleSum (s i) (w i) (A i))) (coeff n f))
    (hd : Decays I f) (hc : constantCoeff f = 0) :
    f = 0 := by
  refine zero_of_rational_sum (fun i ↦ cycleSum_bounded (hA i)) ?_ hf hd hc
  intro d
  obtain ⟨N, hN⟩ := hw d
  refine ⟨N, fun i hi n ↦ ?_⟩
  rw [cycleSum, map_sum]
  refine (I ^ d).sum_mem fun j hj ↦ ?_
  rw [coeff_C_mul]
  exact Ideal.mul_mem_right _ _ (hN i hi j hj)

end Turns.Decay
