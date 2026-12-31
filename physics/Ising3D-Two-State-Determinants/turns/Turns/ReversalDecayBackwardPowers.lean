import Turns.ReversalDecayBackwardCT

/-!
# Backward propagation for powers of a perturbation

Expand the j-th power using words of length j. Only the ray bound for
the original numerator E is assumed. All subsequent bounds, including
the case of repeated roots in the denominator, follow automatically.
-/

noncomputable section
namespace Turns.Decay.Backward

open PowerSeries Walk ReversalTensor
variable {R : Type*} [CommRing R]
variable {ι : Type*}

/-- Sum the exponents of a word of monomials. -/
def Term.collect (A : ι → Term (Fin 3)) (hA : ∀ i, (A i).j = 1)
    {k : ℕ} (p : Fin k → ι) : Term (Fin 3) where
  j := k
  r i := ∑ n, (A (p n)).r i
  s i := ∑ n, (A (p n)).s i
  hr i := by
    calc
      _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun n _ ↦ by
        simpa [hA] using (A (p n)).hr i
      _ = 2*k := by simp [Nat.mul_comm]
  hs i := by
    calc
      _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun n _ ↦ by
        simpa [hA] using (A (p n)).hs i
      _ = 2*k := by simp [Nat.mul_comm]

theorem Term.collect_monomial (A : ι → Term (Fin 3)) (hA : ∀ i, (A i).j = 1)
    {k : ℕ} (p : Fin k → ι) :
    (Term.collect A hA p).monomial (R := R) =
      ∏ n, (A (p n)).monomial := by
  unfold monomial
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rfl

/-- In applications E is (P - P₀)/π and c j absorbs (-1)^(j-1)π^j/j,
together with the fixed denominator-clearing multiplier. -/
theorem zero_of_perturbation [Fintype ι]
    {I : Ideal R} [IsHausdorff I R] {a d : R} (hd : IsUnit d)
    {w : ι → R} {A : ι → Term (Fin 3)} {E : (Walk.Laurent R)⟦X⟧}
    (hA : ∀ i, (A i).j = 1) (hE : E = ∑ i, scalar (w i) * (A i).monomial)
    {f : R⟦X⟧} (hf : Decays I f) (hc : constantCoeff f = 0)
    {c : ℕ → R} (e : ℕ) (hw : ∀ j, c j ∈ I ^ (j - e * (1 + Nat.log 3 j)))
    (he : ∀ n, HasAdicSum I
      (fun j ↦ c j * coeff (2*n) (Moment.ct R ((E * invOfUnit (base a d) 1)^j)))
      (coeff n f)) : f = 0 := by
  classical
  let words (j : ℕ) : Finset (Σ k : ℕ, Fin k → ι) :=
    ({j} : Finset ℕ).sigma (fun k ↦ (Finset.univ : Finset (Fin k → ι)))
  refine zero_of_laurent_levels hd (a := a) (s := words)
    (P := fun j ↦ scalar (c j) * E^j)
    (A := fun _ z ↦ Term.collect A hA z.2)
    (w := fun j z ↦ c j * ∏ n, w (z.2 n)) hf hc e ?_ ?_ ?_ ?_
  · exact fun j z _ ↦ Ideal.mul_mem_right _ _ (hw j)
  · intro j z hz
    exact Finset.mem_singleton.mp (Finset.mem_sigma.mp hz).1
  · intro j
    unfold words
    rw [Finset.sum_sigma, Finset.sum_singleton, hE, Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.prod_mul_distrib, Term.collect_monomial, map_mul, map_prod, mul_assoc]
  · intro n
    simpa only [mul_assoc, ct_scalar_mul, coeff_C_mul, mul_pow] using he n

end Turns.Decay.Backward
