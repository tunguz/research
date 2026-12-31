import Turns.ReversalProjection

/-!
# Additive projection of a formal logarithm

We construct the two factors over the original integral ring. Only after
factorization do we extend the scalars to form the formal logarithms.
-/
noncomputable section
namespace Turns.Projection

open PowerSeries Finset

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra ℚ K]

private theorem subgroup_pow (A : AddSubgroup R)
    (hm : ∀ {x y}, x ∈ A → y ∈ A → x * y ∈ A)
    {a : R⟦X⟧} (ha : ∀ n, coeff n a ∈ A) (n m : ℕ) :
    coeff n ((-(X * a))^(m+1)) ∈ A := by
  have hc (i : ℕ) : coeff i (-(X * a)) ∈ A := by
    rw [map_neg]
    apply A.neg_mem
    cases i with
    | zero => simp
    | succ i => rw [coeff_succ_X_mul]; exact ha _
  induction m generalizing n with
  | zero => rw [zero_add, pow_one]; exact hc _
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact A.sum_mem fun _ _ => hm (ih _) (hc _)

theorem logExpansion (ι : R →+* K) (a : R⟦X⟧) (n : ℕ) :
    coeff n (logOf (PowerSeries.map ι (1 + X * a))) =
      ∑ m ∈ range n, (-1 / (↑m + 1) : ℚ) • ι (coeff n ((-(X * a))^(m+1))) := by
  rw [show PowerSeries.map ι (1 + X * a) =
    1 - PowerSeries.map ι (-(X * a)) by simp, Axis.coeff_log_complement _ (by simp),
    Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, map_zero, zero_mul, add_zero, ← map_pow,
    PowerSeries.coeff_map, Nat.cast_add, Nat.cast_one, Algebra.smul_def]

/-- Every rational linear test that kills one side kills its full
logarithm. Taking 1 minus the projection gives the other half. -/
theorem annihilates_log (A : AddSubgroup R)
    (hm : ∀ {x y}, x ∈ A → y ∈ A → x * y ∈ A)
    (ι : R →+* K) (p : K →+ K) (hp : ∀ a ∈ A, p (ι a) = 0)
    {a : R⟦X⟧} (ha : ∀ n, coeff n a ∈ A) (n : ℕ) :
    p (coeff n (logOf (PowerSeries.map ι (1 + X * a)))) = 0 := by
  rw [logExpansion, map_sum]
  exact sum_eq_zero fun m _ => by
    rw [map_rat_smul, hp _ (subgroup_pow A hm ha n m), smul_zero]

theorem Split.part_log (S : Split R) (ι : R →+* K) (p : K →+ K)
    (ha : ∀ a ∈ S.left, p (ι a) = ι a) (hb : ∀ b ∈ S.right, p (ι b) = 0)
    {Z : R⟦X⟧} (h0 : constantCoeff Z = 1) (hz : ∀ n, coeff (n+1) Z ∈ S.ambient)
    (n : ℕ) : p (coeff n (logOf (PowerSeries.map ι Z))) =
      coeff n (logOf (PowerSeries.map ι (1 + X * S.A Z))) := by
  have hl := annihilates_log S.left S.lmul ι (p - AddMonoidHom.id K)
    (by intro a h; simp [ha a h]) (fun i => (S.factors_mem hz i).1) n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero] at hl
  have hr := annihilates_log S.right S.rmul ι p hb (fun i => (S.factors_mem hz i).2) n
  conv_lhs => rw [S.factors h0, map_mul, Axis.logOf_mul _ _ (by simp) (by simp),
    map_add, map_add, hl, hr, add_zero]

end Turns.Projection
