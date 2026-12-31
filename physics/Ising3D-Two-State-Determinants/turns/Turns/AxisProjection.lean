import Turns.AxisMoments

/-!
# The three-axis coefficient ring

Place the signed run series in a common power series ring with three
independent Laurent variables. The linear map `project` selects displacement
zero in each of the three variables.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries

/-- Three independent displacement variables, ordered from outer to inner. -/
abbrev AxisRing (K : Type*) [Field K] :=
  LaurentPolynomial (LaurentPolynomial (LaurentPolynomial K))

variable {K : Type*} [Field K]

/-- Include a scalar as a constant Laurent polynomial. -/
def embed : K →+* AxisRing K := algebraMap K (AxisRing K)

/-- The joint Laurent constant term. -/
def project : AxisRing K →ₗ[K] K where
  toFun p := (((p.coeff 0).coeff 0).coeff 0)
  map_add' p q := by simp
  map_smul' c p := by simp [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

theorem project_embed_mul (c : K) (x : AxisRing K) :
    project (embed c * x) = c * project x := by
  rw [embed, ← Algebra.smul_def, map_smul, smul_eq_mul]

@[simp] theorem project_one : project (1 : AxisRing K) = (1 : K) := by
  change ((((1 : AxisRing K).coeff 0).coeff 0).coeff 0) = 1
  simp

@[simp] theorem project_embed (c : K) : project (embed c) = c := by
  simpa using project_embed_mul c 1

theorem project_coeff (n : ℕ) (p : PowerSeries (AxisRing K)) :
    project (coeff n p) = coeff n (projectAxis (projectAxis (projectAxis p))) := by
  simp only [projectAxis, ctCoeff, coeff_mk]
  rfl

variable [CharZero K]

theorem embed_rat (q : ℚ) :
    embed (algebraMap ℚ K q) = algebraMap ℚ (AxisRing K) q := by
  rw [embed, ← IsScalarTower.algebraMap_apply]

/-- First axis, with ray sign `s` in both patterns. -/
def R1 (a : K) (_b : Pattern) (s : ℚ) : PowerSeries (AxisRing K) :=
  let e := (LaurentPolynomial.C (R := LaurentPolynomial K)).comp LaurentPolynomial.C
  PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ e)
    (signedRuns a (algebraMap ℚ K s))

/-- Second axis. Its negative ray has sign `-s` in the mixed pattern. -/
def R2 (a : K) (b : Pattern) (s : ℚ) : PowerSeries (AxisRing K) :=
  let t := if b = .uniform then s else -s
  PowerSeries.map LaurentPolynomial.C
    (PowerSeries.map (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.C)
      (signedRuns a (algebraMap ℚ K t)))

/-- Third axis, with the same sign as the second. -/
def R3 (a : K) (b : Pattern) (s : ℚ) : PowerSeries (AxisRing K) :=
  let t := if b = .uniform then s else -s
  PowerSeries.map LaurentPolynomial.C
    (PowerSeries.map LaurentPolynomial.C (signedRuns a (algebraMap ℚ K t)))

omit [CharZero K] in
private theorem coeff_zero_signedRuns (a s : K) : coeff 0 (signedRuns a s) = 0 := by
  rw [signedRuns, map_add, coeff_ray, coeff_ray]
  simp [run]

@[simp] theorem constantCoeff_R1 (a : K) (b : Pattern) (s : ℚ) :
    constantCoeff (R1 a b s) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [R1, coeff_map, coeff_zero_signedRuns, map_zero]

@[simp] theorem constantCoeff_R2 (a : K) (b : Pattern) (s : ℚ) :
    constantCoeff (R2 a b s) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [R2, coeff_map, coeff_zero_signedRuns, map_zero]

@[simp] theorem constantCoeff_R3 (a : K) (b : Pattern) (s : ℚ) :
    constantCoeff (R3 a b s) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp only [R3, coeff_map, coeff_zero_signedRuns, map_zero]

/-- The common-ring monomial exactly reproduces the three independent factors. -/
theorem runs_eq_independentProduct (a : K) (b : Pattern) (s : ℚ) (k₁ k₂ k₃ : ℕ) :
    let t := if b = .uniform then s else -s
    R1 a b s ^ k₁ * R2 a b s ^ k₂ * R3 a b s ^ k₃ =
      independentProduct (signedRuns a (algebraMap ℚ K s) ^ k₁)
        (signedRuns a (algebraMap ℚ K t) ^ k₂) (signedRuns a (algebraMap ℚ K t) ^ k₃) := by
  simp only [R1, R2, R3, independentProduct, map_pow, map_mul, mul_assoc]

/-- The displacement-zero coefficient of an axis monomial, including its
full dependence on the straight weight. -/
theorem project_coeff_runs (a : K) (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    project (coeff (2*j) (R1 a b s ^ k₁ * R2 a b s ^ k₂ * R3 a b s ^ k₃)) =
      a ^ (2*j - (k₁+k₂+k₃)) * algebraMap ℚ K (jointMoment b s k₁ k₂ k₃ j) := by
  rw [project_coeff, runs_eq_independentProduct]
  exact jointMoment_constant_term a b s k₁ k₂ k₃ j

theorem project_coeff_runs_odd (a : K) (b : Pattern) (s : ℚ) (k₁ k₂ k₃ j : ℕ) :
    project (coeff (2*j+1) (R1 a b s ^ k₁ * R2 a b s ^ k₂ * R3 a b s ^ k₃)) = 0 := by
  rw [project_coeff, runs_eq_independentProduct, projectAxis_independentProduct,
    projectAxis_signedRuns, projectAxis_signedRuns, projectAxis_signedRuns,
    ← map_mul, ← map_mul, coeff_expand_of_not_dvd _ _ _ (by omega)]

end Turns.Axis
