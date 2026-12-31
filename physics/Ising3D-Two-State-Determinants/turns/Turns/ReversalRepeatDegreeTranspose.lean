import Turns.ReversalRepeatDegreeIdentify

/-!
# Reversing the order of the grading and bond variables

For each bidegree, substitution of a series vanishing on both axes
uses only finitely many powers in either presentation. These lemmas
compare the same finite sums, including every rational denominator.
-/

noncomputable section
namespace Turns.RepeatDegree
open PowerSeries

variable {R : Type*} [CommRing R]

def transpose (R : Type*) [CommRing R] : R⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧ where
  toFun f := mk fun d => mk fun i => coeff d (coeff i f)
  map_zero' := by
    ext1 d; ext1 i
    simp
  map_one' := by
    ext1 d; ext1 i
    by_cases hd : d = 0 <;> by_cases hi : i = 0 <;> simp [coeff_one, hd, hi]
  map_add' f g := by
    ext1 d; ext1 i
    simp
  map_mul' f g := by
    ext1 d; ext1 i
    simp only [coeff_mk, coeff_mul, map_sum]
    rw [Finset.sum_comm]

theorem coeff_transpose (f : R⟦X⟧⟦X⟧) (m n : ℕ) :
    coeff n (coeff m (transpose R f)) = coeff m (coeff n f) := by
  change coeff n (coeff m (mk fun d => mk fun i => coeff d (coeff i f))) = _
  rw [coeff_mk, coeff_mk]

theorem transpose_involution (f : R⟦X⟧⟦X⟧) : transpose R (transpose R f) = f := by
  ext1 m; ext1 n; rw [coeff_transpose, coeff_transpose]

theorem transpose_C (f : R⟦X⟧) : transpose R (C f) = PowerSeries.map C f := by
  ext1 m; ext1 n
  rw [coeff_transpose, coeff_map, coeff_C, coeff_C]
  split <;> simp

theorem transpose_constant (f : R⟦X⟧⟦X⟧) :
    constantCoeff (transpose R f) = PowerSeries.map constantCoeff f := by
  ext1 m
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_transpose, coeff_map,
    coeff_zero_eq_constantCoeff_apply]

private theorem coeff_subst_upto (f a : R⟦X⟧) (ha : constantCoeff a = 0)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (f.subst a) = ∑ k ∈ Finset.range (N+1), coeff k f * coeff n (a^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (N+1))]
  · simp only [smul_eq_mul]
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra! h
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr ha
  apply hk
  dsimp only
  rw [hb, mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]

theorem transpose_subst (f : R⟦X⟧) (a : R⟦X⟧⟦X⟧) (ha : constantCoeff a = 0)
    (ha' : constantCoeff (transpose R a) = 0) :
    transpose R ((PowerSeries.map C f).subst a) =
      (PowerSeries.map C f).subst (transpose R a) := by
  ext1 m; ext1 n
  rw [coeff_transpose, coeff_subst_upto _ a ha (Nat.le_max_right m n),
    coeff_subst_upto _ _ ha' (Nat.le_max_left m n), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_map, coeff_C_mul, coeff_C_mul, ← map_pow, coeff_transpose]

variable [Algebra ℚ R]

theorem transpose_log (a : R⟦X⟧⟦X⟧) (ha : constantCoeff a = 1)
    (ha' : constantCoeff (transpose R a) = 1) :
    transpose R (logOf a) = logOf (transpose R a) := by
  have h : PowerSeries.log R⟦X⟧ = PowerSeries.map C (PowerSeries.log R) := by
    exact (map_log (A := R) (A' := R⟦X⟧) C).symm
  rw [logOf_eq, logOf_eq, h, transpose_subst _ _ (by simp [ha]) (by simp [ha']), map_sub, map_one]

theorem transpose_exp (a : R⟦X⟧⟦X⟧) (ha : constantCoeff a = 0)
    (ha' : constantCoeff (transpose R a) = 0) :
    transpose R ((PowerSeries.exp R⟦X⟧).subst a) =
      (PowerSeries.exp R⟦X⟧).subst (transpose R a) := by
  have h : PowerSeries.exp R⟦X⟧ = PowerSeries.map C (PowerSeries.exp R) := by
    ext1 n
    rw [coeff_map, coeff_exp, coeff_exp, PowerSeries.algebraMap_apply]
  rw [h, transpose_subst _ _ ha ha']

theorem log_map {S : Type*} [CommRing S] [Algebra ℚ S] (σ : R →+* S)
    (a : R⟦X⟧) (ha : constantCoeff a = 1) :
    logOf (PowerSeries.map σ a) = PowerSeries.map σ (logOf a) := by
  ext1 n
  have h : constantCoeff (1-a) = 0 := by simp [ha]
  have h' : constantCoeff (1-PowerSeries.map σ a) = 0 := by
    rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply (PowerSeries.map _ _),
      coeff_map, coeff_zero_eq_constantCoeff_apply, ha, map_one, sub_self]
  have h₁ := Axis.coeff_log_complement _ h n
  have h₂ := Axis.coeff_log_complement _ h' n
  rw [sub_sub_cancel] at h₁ h₂
  rw [coeff_map, h₁, h₂, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, RingHom.map_rat_algebraMap, ← coeff_map, map_pow (PowerSeries.map σ), map_sub (PowerSeries.map σ), map_one (PowerSeries.map σ)]

end Turns.RepeatDegree
