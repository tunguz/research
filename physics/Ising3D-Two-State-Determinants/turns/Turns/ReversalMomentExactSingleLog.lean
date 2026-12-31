import Turns.ReversalMomentExactSingle

/-!
# The distinguished axis in every homogeneous marker row

An independent polynomial Y labels that axis. Factoring out Q removes a
summand whose logarithm is constant in Y. From the remaining formal
logarithm, only its jth power contributes to section j. The missing-term
case j larger than the marker degree is handled by divisibility by X.
-/

noncomputable section
namespace Turns.ReversalMoment.Single
open PowerSeries

variable {R : Type*} [CommRing R]

def marked (V : R⟦X⟧⟦X⟧) : B R := C (C Polynomial.X) * J R V

theorem cancel {Q P A : R⟦X⟧} (hQ : constantCoeff Q = 1) (hP : constantCoeff P = 0)
    (ha : Q * A = -P) : constantCoeff A = 0 := by
  have h := congrArg constantCoeff ha
  rwa [map_mul, hQ, one_mul, map_neg, hP, neg_zero] at h

theorem factor {Q P₀ P₁ P₂ A₀ A₁ A₂ : R⟦X⟧}
    (a₀ : Q * A₀ = -P₀) (a₁ : Q * A₁ = -P₁) (a₂ : Q * A₂ = -P₂) :
    line Q P₀ P₁ P₂ = J R (C Q) * (1 - marked (quad A₀ A₁ A₂)) := by
  have hp : C Q * quad A₀ A₁ A₂ = -quad P₀ P₁ P₂ := by
    rw [quad, quad, mul_add, mul_add, ← mul_assoc, ← mul_assoc (C Q),
      ← map_mul, ← map_mul, ← map_mul, a₀, a₁, a₂, map_neg, map_neg, map_neg]
    simp only [neg_mul]
    abel
  rw [line, marked, mul_sub, mul_one, mul_left_comm (J R (C Q)), ← map_mul (J R), hp,
    map_neg, mul_neg, sub_neg_eq_add]

variable [Algebra ℚ R]

theorem term (V : R⟦X⟧⟦X⟧) (c : ℚ) (m d j i : ℕ) :
    (coeff d (algebraMap ℚ (Polynomial R)⟦X⟧ c * coeff m (marked V ^ i))).coeff j =
      if j = i then algebraMap ℚ R c * coeff m (coeff d (V^i)) else 0 := by
  rw [marked, mul_pow, ← map_pow C, ← map_pow C, ← map_pow (J R), coeff_C_mul,
    PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply, coeff_C_mul,
    coeff_C_mul, coeff_J, Polynomial.coeff_C_mul,
    mul_comm ((Polynomial.X : Polynomial R)^i), Polynomial.coeff_C_mul_X_pow,
    mul_ite, mul_zero]

theorem marked_log (V : R⟦X⟧⟦X⟧) (hV : constantCoeff (marked V) = 0) (m d j : ℕ) :
    (coeff d (coeff m (logOf (1 - marked V)))).coeff j =
      algebraMap ℚ R (-1 / (j : ℚ)) * coeff m (coeff d (V^j)) := by
  rw [Axis.coeff_log_complement _ hV, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single j]
  · rw [term, ite_eq_left rfl]
  · intro i _ hi
    rw [term, ite_eq_right hi.symm]
  · intro hj
    obtain ⟨G,hG⟩ := X_dvd_iff.mpr hV
    rw [hG, mul_pow, coeff_X_pow_mul', ite_eq_right (by simp at hj; omega)]
    simp

theorem constant_log (Q : R⟦X⟧) (hQ : constantCoeff Q = 1) (m d j : ℕ) (hj : 0 < j) :
    (coeff d (coeff m (logOf (J R (C Q))))).coeff j = 0 := by
  rw [J_C, embed, RepeatDegree.log_map _ _ hQ]
  change (coeff d (coeff m (embed R (logOf Q)))).coeff j = 0
  rw [← J_C, coeff_J, Polynomial.coeff_C, ite_eq_right hj.ne']

theorem extract {Q P₀ P₁ P₂ A₀ A₁ A₂ : R⟦X⟧}
    (hQ : constantCoeff Q = 1)
    (h₀ : constantCoeff P₀ = 0) (h₁ : constantCoeff P₁ = 0) (h₂ : constantCoeff P₂ = 0)
    (a₀ : Q * A₀ = -P₀) (a₁ : Q * A₁ = -P₁) (a₂ : Q * A₂ = -P₂)
    (j d : ℕ) (hj : 0 < j) :
    sectionY (-logOf (line Q P₀ P₁ P₂)) j d =
      (j:ℚ)⁻¹ • coeff d ((C A₀ * X^2 + C A₁ * X + C A₂)^j) := by
  have hV : constantCoeff (marked (quad A₀ A₁ A₂)) = 0 := by
    rw [marked, map_mul, constant_quad _ _ _ (cancel hQ h₀ a₀)
      (cancel hQ h₁ a₁) (cancel hQ h₂ a₂), mul_zero]
  rw [factor a₀ a₁ a₂, Axis.logOf_mul _ _ (constant_factor _ hQ)
    (by rw [map_sub, map_one, hV, sub_zero])]
  ext1 m
  rw [sectionY, coeff_mk, map_neg, map_neg, Polynomial.coeff_neg, map_add, map_add,
    Polynomial.coeff_add, constant_log _ hQ _ _ _ hj, zero_add, marked_log _ hV,
    neg_div, one_div, map_neg, neg_mul, neg_neg, coeff_smul, Algebra.smul_def]
  rfl

end Turns.ReversalMoment.Single
