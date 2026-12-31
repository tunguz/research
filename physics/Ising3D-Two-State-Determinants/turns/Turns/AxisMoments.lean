import Mathlib.RingTheory.PowerSeries.Expand
import Turns.AxisRuns
import Turns.AxisElimination

/-!
# From Laurent constant terms to the rational moments

Independent Laurent variables allow extracting the zero-displacement term of
each factor separately. The remaining length series contain only even powers.
We count pairs of steps and convolve the resulting three series.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries Finset

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The rational moment used in the elimination is the actual Laurent
constant term after removing the overall degree in the straight weight. -/
theorem ctCoeff_eq_singleMoment (a : K) (s : ℚ) (k j : ℕ) :
    ctCoeff (2 * j) (signedRuns a (algebraMap ℚ K s) ^ k) =
      a ^ (2 * j - k) * algebraMap ℚ K (singleMoment s k j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [mul_zero, ctCoeff_signedRuns_pow_zero]
    by_cases hk : k = 0 <;> simp [singleMoment, hk]
  rw [ctCoeff_signedRuns_pow _ _ k hj]
  simp [singleMoment, hj.ne']

theorem singleMoment_short (s : ℚ) {k j : ℕ} (h : 2 * j < k) :
    singleMoment s k j = 0 := by
  have he := ctCoeff_eq_singleMoment (1 : ℚ) s k j
  rw [ctCoeff_signedRuns_pow_short _ _ h] at he
  simpa using he.symm

/-- The projected series in the variable counting pairs of steps. -/
def momentSeries (a : K) (s : ℚ) (k : ℕ) : K⟦X⟧ :=
  mk fun i => ctCoeff (2 * i) (signedRuns a (algebraMap ℚ K s) ^ k)

theorem coeff_momentSeries (a : K) (s : ℚ) (k j : ℕ) :
    coeff j (momentSeries a s k) =
      a ^ (2 * j - k) * algebraMap ℚ K (singleMoment s k j) := by
  rw [momentSeries, coeff_mk, ctCoeff_eq_singleMoment]

private theorem triple_factor (a : K) (s t : ℚ) (k₁ k₂ k₃ j i l : ℕ)
    (hi : i ≤ j) (hl : l ≤ j-i) :
    coeff i (momentSeries a s k₁) *
      (coeff l (momentSeries a t k₂) * coeff (j-i-l) (momentSeries a t k₃)) =
    a ^ (2*j - (k₁+k₂+k₃)) *
      algebraMap ℚ K
        (singleMoment s k₁ i * singleMoment t k₂ l * singleMoment t k₃ (j-i-l)) := by
  simp only [coeff_momentSeries, map_mul]
  by_cases h₁ : 2*i < k₁
  · simp [singleMoment_short s h₁]
  by_cases h₂ : 2*l < k₂
  · simp [singleMoment_short t h₂]
  by_cases h₃ : 2*(j-i-l) < k₃
  · simp [singleMoment_short t h₃]
  rw [show 2*j - (k₁+k₂+k₃) =
      (2*i-k₁) + (2*l-k₂) + (2*(j-i-l)-k₃) by omega, pow_add, pow_add]
  ring

/-- Exactly the convolution and scaling used by both sign patterns. This
holds over every commutative ℚ-algebra, even for straight weight zero. -/
theorem coeff_eq_jointMoment (a : K) (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    let t := if b = .uniform then s else -s
    coeff j (momentSeries a s k₁ * (momentSeries a t k₂ * momentSeries a t k₃)) =
      a ^ (2*j - (k₁+k₂+k₃)) * algebraMap ℚ K (jointMoment b s k₁ k₂ k₃ j) := by
  intro t
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, jointMoment]
  simp only [map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply sum_congr rfl
  intro l hl
  exact triple_factor _ _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))
    (Nat.le_of_lt_succ (mem_range.mp hl))

/-- Run exponents and straight-weight degree of a grouped logarithm monomial
with multiplicities `u,v,w,h` of the three pairs and the triangle. -/
theorem coeff_grouped_moment (a : K) (b : Pattern) (s : ℚ) (u v w h j : ℕ) :
    let t := if b = .uniform then s else -s
    coeff j (momentSeries a s (v+w+h) *
      (momentSeries a t (w+u+h) * momentSeries a t (u+v+h))) =
      a ^ (2*j - 2*(u+v+w+h) - h) *
        algebraMap ℚ K (jointMoment b s (v+w+h) (w+u+h) (u+v+h) j) := by
  rw [show 2*j - 2*(u+v+w+h) - h =
      2*j - ((v+w+h)+(w+u+h)+(u+v+h)) by omega]
  exact coeff_eq_jointMoment a b s _ _ _ j

/-- The early terms omitted by the finite coefficient routines all vanish. -/
theorem jointMoment_truncated (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    let t := if b = .uniform then s else -s
    jointMoment b s k₁ k₂ k₃ j =
      ∑ i ∈ Ico ((k₁+1)/2) (j+1), singleMoment s k₁ i *
        ∑ l ∈ Ico ((k₂+1)/2) (j-i+1),
          singleMoment t k₂ l * singleMoment t k₃ (j-i-l) := by
  intro t
  have sub (k n : ℕ) : Ico ((k+1)/2) (n+1) ⊆ range (n+1) :=
    fun _ h => mem_range.mpr (mem_Ico.mp h).2
  rw [jointMoment, ← sum_subset (sub k₁ j)]
  · apply sum_congr rfl
    intro i _
    rw [← sum_subset (sub k₂ (j-i)), Finset.mul_sum]
    · exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    · intro l hl hout
      simp only [mem_Ico, mem_range] at hl hout
      rw [singleMoment_short t (show 2*l < k₂ by omega), mul_zero, zero_mul]
  · intro i hi hout
    simp only [mem_Ico, mem_range] at hi hout
    simp [singleMoment_short s (show 2*i < k₁ by omega)]

/-- Logarithm terms using more steps than the target order cannot contribute. -/
theorem jointMoment_short (b : Pattern) (s : ℚ) {k₁ k₂ k₃ j : ℕ}
    (h : 2*j < k₁+k₂+k₃) : jointMoment b s k₁ k₂ k₃ j = 0 := by
  rw [jointMoment_truncated]
  apply sum_eq_zero
  intro i hi
  rw [mem_Ico] at hi
  rw [sum_eq_zero, mul_zero]
  intro l hl
  rw [mem_Ico] at hl
  rw [singleMoment_short _ (show 2*(j-i-l) < k₃ by omega), mul_zero]

theorem singleMoment_antisymmetric (k j : ℕ) : singleMoment (-1) (2*k+1) j = 0 := by
  have h := ctCoeff_eq_singleMoment (1 : ℚ) (-1) (2*k+1) j
  simpa [ctCoeff_signedRuns_antisymmetric] using h.symm

/-- The final two axes always have the same sign. -/
theorem jointMoment_swap_last (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    jointMoment b s k₁ k₂ k₃ j = jointMoment b s k₁ k₃ k₂ j := by
  have h := coeff_eq_jointMoment (1 : ℚ) b s k₁ k₂ k₃ j
  have h' := coeff_eq_jointMoment (1 : ℚ) b s k₁ k₃ k₂ j
  dsimp only at h h'
  rw [mul_comm (momentSeries _ _ k₂) (momentSeries _ _ k₃)] at h
  simpa using h.symm.trans h'

/-- With uniform signs both adjacent swaps preserve the moment, allowing
permutation of all three axis powers in the grouped sum. -/
theorem jointMoment_swap_first (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    jointMoment .uniform s k₁ k₂ k₃ j = jointMoment .uniform s k₂ k₁ k₃ j := by
  have h := coeff_eq_jointMoment (1 : ℚ) .uniform s k₁ k₂ k₃ j
  have h' := coeff_eq_jointMoment (1 : ℚ) .uniform s k₂ k₁ k₃ j
  simp only [↓reduceIte] at h h'
  rw [mul_left_comm] at h
  simpa using h.symm.trans h'

/-! ## Independent Laurent variables -/

section Independent

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Take the Laurent constant term coefficientwise in the original length variable. -/
def projectAxis (f : PowerSeries (LaurentPolynomial R)) : R⟦X⟧ :=
  mk fun n => ctCoeff n f

theorem projectAxis_map (e : R →+* S) (f : PowerSeries (LaurentPolynomial R)) :
    projectAxis (PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ e) f) =
      PowerSeries.map e (projectAxis f) := by
  ext1 n
  simp only [projectAxis, coeff_mk, ctCoeff, coeff_map, AddMonoidAlgebra.coeff_mapRingHom]

theorem projectAxis_mul (f : PowerSeries (LaurentPolynomial R)) (g : R⟦X⟧) :
    projectAxis (f * PowerSeries.map LaurentPolynomial.C g) = projectAxis f * g := by
  ext1 n
  simp only [projectAxis, coeff_mk, ctCoeff, coeff_mul, coeff_map, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_mul_single_zero]

/-- Put three one-variable factors on independent Laurent variables and multiply. -/
def independentProduct (f g h : PowerSeries (LaurentPolynomial R)) :
    PowerSeries (LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R))) :=
  let e := (LaurentPolynomial.C (R := LaurentPolynomial R)).comp LaurentPolynomial.C
  PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ e) f *
    PowerSeries.map LaurentPolynomial.C
      (PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.C) g *
        PowerSeries.map LaurentPolynomial.C h)

theorem projectAxis_independentProduct (f g h : PowerSeries (LaurentPolynomial R)) :
    projectAxis (projectAxis (projectAxis (independentProduct f g h))) =
      projectAxis f * (projectAxis g * projectAxis h) := by
  rw [independentProduct, projectAxis_mul, projectAxis_map]
  rw [PowerSeries.map_comp, RingHom.comp_apply, mul_comm, projectAxis_mul, projectAxis_mul,
    projectAxis_mul, projectAxis_map, mul_comm, mul_comm _ h, projectAxis_mul,
    mul_comm _ (projectAxis g)]

end Independent

theorem projectAxis_signedRuns (a : K) (s : ℚ) (k : ℕ) :
    projectAxis (signedRuns a (algebraMap ℚ K s) ^ k) =
      expand 2 (by decide) (momentSeries a s k) := by
  ext1 n
  rcases (show ∃ j, n = 2*j ∨ n = 2*j+1 from ⟨n/2, by omega⟩) with ⟨j, rfl | rfl⟩
  · rw [coeff_expand_mul, momentSeries, coeff_mk, projectAxis, coeff_mk]
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega), projectAxis, coeff_mk,
      ctCoeff_signedRuns_pow_odd]

/-- Extracting all three Laurent constant terms from the actual product in
the length variable gives the rational coefficient used by the verifier. -/
theorem jointMoment_constant_term (a : K) (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    let t := if b = .uniform then s else -s
    let p := independentProduct (signedRuns a (algebraMap ℚ K s) ^ k₁)
      (signedRuns a (algebraMap ℚ K t) ^ k₂) (signedRuns a (algebraMap ℚ K t) ^ k₃)
    coeff (2*j) (projectAxis (projectAxis (projectAxis p))) =
      a ^ (2*j - (k₁+k₂+k₃)) * algebraMap ℚ K (jointMoment b s k₁ k₂ k₃ j) := by
  dsimp only
  rw [projectAxis_independentProduct, projectAxis_signedRuns, projectAxis_signedRuns,
    projectAxis_signedRuns, ← map_mul, ← map_mul, coeff_expand_mul]
  exact coeff_eq_jointMoment a b s k₁ k₂ k₃ j

end Turns.Axis
