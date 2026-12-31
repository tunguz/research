import Turns.ReversalProjectionEvalLog

/-!
# The evaluated proper factor

A projective test π is the proper projection followed by expansion at
infinity. It need only be multiplicative on the proper part. In particular
the argument never requires an expansion at infinity of a pole with
nonunit reciprocal root.
-/
noncomputable section
namespace Turns.Projection.Split
open PowerSeries Finset

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra ℚ F]
variable {K : Type*} [NormedField K] [CharZero K]
variable (S : Split R) (ι : R →+* F) (π : F →+ K⟦X⟧)

/-- Expand each parameter coefficient separately into powers of 1/Y. -/
def project (U : R⟦X⟧) : K⟦X⟧⟦X⟧ :=
  PowerSeries.mk fun n => π (ι (coeff n U))

omit [CharZero K] [Algebra ℚ F] in
private theorem pow_mem {U : R⟦X⟧} (hU : ∀ n, coeff n U ∈ S.left) (m n : ℕ) :
    coeff n (U^(m+1)) ∈ S.left := by
  induction m generalizing n with
  | zero => rw [zero_add, pow_one]; exact hU _
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact S.left.sum_mem fun _ _ => S.lmul (ih _) (hU _)

variable (hm : ∀ a ∈ S.left, ∀ b ∈ S.left, π (ι (a*b)) = π (ι a) * π (ι b))

include hm in
omit [CharZero K] [Algebra ℚ F] in
theorem project_pow {U : R⟦X⟧} (hU : ∀ n, coeff n U ∈ S.left) (m n : ℕ) :
    π (ι (coeff n (U^(m+1)))) = coeff n ((project ι π U)^(m+1)) := by
  induction m generalizing n with
  | zero => rw [zero_add, pow_one, pow_one, project, coeff_mk]
  | succ m ih =>
    rw [pow_succ U, pow_succ (project ι π U), coeff_mul, map_sum, map_sum, coeff_mul]
    apply sum_congr rfl
    intro ij _
    rw [hm _ (S.pow_mem hU _ _) _ (hU _), ih]
    rw [project, coeff_mk]

omit [CharZero K] [Algebra ℚ F] in
theorem neg_mem {a : R⟦X⟧} (ha : ∀ n, coeff n a ∈ S.left) (n : ℕ) :
    coeff n (-(X * a)) ∈ S.left := by
  rw [map_neg]
  apply S.left.neg_mem
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul]; exact ha _

include hm in
theorem log_of_project {a : R⟦X⟧} (ha : ∀ n, coeff n a ∈ S.left) (n : ℕ) :
    π (coeff n (logOf (PowerSeries.map ι (1 + X * a)))) =
      coeff n (logOf (1 - project ι π (-(X*a)))) := by
  have h₀ : constantCoeff (project ι π (-(X*a))) = 0 := by simp [project]
  rw [logExpansion, map_sum, Axis.coeff_log_complement _ h₀, Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, map_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  apply sum_congr rfl
  intro m _
  rw [map_rat_smul, S.project_pow ι π hm (S.neg_mem ha), Algebra.smul_def]

include hm in
theorem log_separation (hb : ∀ b ∈ S.right, π (ι b) = 0)
    {Z : R⟦X⟧} (h0 : constantCoeff Z = 1) (hz : ∀ n, coeff (n+1) Z ∈ S.ambient)
    (n : ℕ) : π (coeff n (logOf (PowerSeries.map ι Z))) =
      coeff n (logOf (1 - project ι π (-(X * S.A Z)))) := by
  have hl := S.log_of_project ι π hm (fun i => (S.factors_mem hz i).1) n
  have hr : π (coeff n (logOf (PowerSeries.map ι (1 + X * S.B Z)))) = 0 := by
    rw [logExpansion, map_sum]
    apply sum_eq_zero
    intro m _
    rw [map_rat_smul, hb, smul_zero]
    have h := S.factors_mem hz
    have hpow (k i : ℕ) : coeff i ((-(X * S.B Z))^(k+1)) ∈ S.right := by
      have hbase (i : ℕ) : coeff i (-(X * S.B Z)) ∈ S.right := by
        rw [map_neg]
        apply S.right.neg_mem
        cases i with
        | zero => simp
        | succ i => rw [coeff_succ_X_mul]; exact (h i).2
      induction k generalizing i with
      | zero => rw [zero_add, pow_one]; exact hbase _
      | succ k ih =>
        rw [pow_succ, coeff_mul]
        exact S.right.sum_mem fun _ _ => S.rmul (ih _) (hbase _)
    exact hpow m n
  conv_lhs => rw [S.factors h0, map_mul, Axis.logOf_mul _ _ (by simp) (by simp),
    map_add, map_add, hl, hr, add_zero]

include hm in
/-- The all-orders implication used for the proper factor of the norm.
The coefficient bound is only imposed on proper fractions. The assumption
of logarithmic vanishing refers to the original Z, prior to factorization. -/
theorem evaluated_factor [CompleteSpace K] {c : K} (hc : ‖c‖ < 1)
    (hb : ∀ b ∈ S.right, π (ι b) = 0)
    (hprop : ∀ a ∈ S.left, constantCoeff (π (ι a)) = 0)
    (hint : ∀ a ∈ S.left, ∀ j, ‖coeff j (π (ι a))‖ ≤ 1)
    {Z : R⟦X⟧} (h0 : constantCoeff Z = 1) (hz : ∀ n, coeff (n+1) Z ∈ S.ambient)
    (hlog : ∀ j, HasSum (fun n : ℕ =>
      c^n * coeff j (π (coeff n (logOf (PowerSeries.map ι Z))))) 0) :
    Eval c (project ι π (X * S.A Z)) 0 := by
  let U := project ι π (-(X * S.A Z))
  have ha := S.neg_mem (fun n => (S.factors_mem hz n).1)
  have bound (n j : ℕ) : ‖coeff j (coeff n U)‖ ≤ 1 := by
    dsimp only [U]
    rw [project, coeff_mk]
    exact hint _ (ha n) _
  obtain ⟨u, hu⟩ := eval_exists hc bound
  have hh : constantCoeff U = 0 := by simp [U, project]
  have hi (n : ℕ) : constantCoeff (coeff n U) = 0 := by
    dsimp only [U]
    rw [project, coeff_mk]
    exact hprop _ (ha n)
  have hz' : u = 0 := by
    refine hu.of_log_zero hh hi (fun j => (hlog j).congr_fun ?_)
    intro n
    rw [S.log_separation ι π hm hb h0 hz]
  subst u
  have hneg (n : ℕ) : coeff n U = -(coeff n (project ι π (X * S.A Z))) := by
    simp [U, project]
  constructor
  · intro j
    simpa only [hneg, map_neg, mul_neg, norm_neg] using hu.abs j
  · intro j
    simpa only [hneg, map_neg, mul_neg, neg_neg, map_zero, neg_zero] using (hu.sums j).neg

end Turns.Projection.Split
