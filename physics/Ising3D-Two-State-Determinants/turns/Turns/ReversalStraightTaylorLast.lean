import Turns.ReversalStraightTaylorIntegral
import Turns.ReversalProjectionMomentsSigned

/-!
# Reading the last radial exponent from the total degree

Mark all chart variables except B with the same power-series variable,
and evaluate the last variable at one after marking. The remaining
monomial and the marked degree recover the original six exponents.
-/

noncomputable section
namespace Turns.Reversal.Straight.Taylor
open ReversalMixed ProjectionMoments.Pole MvPolynomial
open scoped PowerSeries

/-- The five exponents left after evaluating the radial parameter at one. -/
def restore (d : Exp) : Mon :=
  Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2, d 3, d 4, 0]

private theorem restore_inj {d e : Exp} (h : restore d = restore e) (hm : mass d = mass e) :
    d = e := by
  have hh (i : Fin 6) : restore d i = restore e i := DFunLike.congr_fun h i
  have h₀ : d 0 = e 0 := hh 0
  have h₁ : d 1 = e 1 := hh 1
  have h₂ : d 2 = e 2 := hh 2
  have h₃ : d 3 = e 3 := hh 3
  have h₄ : d 4 = e 4 := hh 4
  have hs (u : Exp) : mass u = u 0 + (u 1 + (u 2 + (u 4 + u 5))) := by
    simp [mass, Fin.sum_univ_succ, Fin.reduceSucc]
  rw [hs, hs, h₀, h₁, h₂, h₄] at hm
  have h₅ : d 5 = e 5 := by simpa using hm
  funext i
  fin_cases i <;> assumption

variable {R : Type*} [CommRing R]

private def axis (i : Fin 6) : (Vars R)⟦X⟧ :=
  if i = 5 then PowerSeries.X else
    if i = 3 then PowerSeries.C (X i) else PowerSeries.X * PowerSeries.C (X i)

private def grade : Vars R →+* (Vars R)⟦X⟧ :=
  eval₂Hom (PowerSeries.C.comp C) axis

private theorem grade_monomial (e : Exp) (a : R) :
    grade (monomial (idx e) a) = PowerSeries.C (monomial (restore e) a) *
      PowerSeries.X ^ mass e := by
  rw [grade, eval₂Hom_monomial, Finsupp.prod_pow, monomial_eq, Finsupp.prod_pow,
    RingHom.comp_apply, map_mul, map_prod, mul_assoc]
  apply congrArg (fun p : (Vars R)⟦X⟧ => PowerSeries.C (C a) * p)
  rw [mass, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i <;> simp [axis, idx, restore, mul_pow, mul_comm]

private theorem grade_coeff (p : Vars R) (d : Exp) :
    (PowerSeries.coeff (mass d) (grade p)).coeff (restore d) = p.coeff (idx d) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    obtain ⟨e,rfl⟩ := idx.surjective m
    rw [grade_monomial, PowerSeries.coeff_C_mul_X_pow, coeff_monomial]
    by_cases he : e = d
    · simp [he, coeff_monomial]
    rw [ite_eq_right (fun h => he (idx.injective h))]
    split
    · rename_i hm
      rw [coeff_monomial, ite_eq_right (fun h => he (restore_inj h hm.symm))]
    · rfl

private theorem eval_amplitude (v M B P E Q χ ρ ℓ : R) (n : ℕ) :
    eval ![1,ρ,ℓ] (Raw.column v M B (χ*P) (χ*E) (χ*Q) n) =
      eval ![χ,ρ,ℓ] (Raw.column v M B P E Q n) := by
  have h (i : Fin 6) : eval ![1,ρ,ℓ] (Raw.chart v M B (χ*P) (χ*E) (χ*Q) i) =
      eval ![χ,ρ,ℓ] (Raw.chart v M B P E Q i) := by
    fin_cases i <;> simp [Raw.chart]
  simp only [Raw.column, Raw.normalize, map_mul, map_sum, map_pow, Finsupp.prod, map_prod,
    eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val_zero, h]

private theorem grade_X (i : Fin 6) :
    grade (X i : Vars R) = axis i := eval₂Hom_X' _ _ _

private theorem grade_C (a : R) :
    grade (C a) = PowerSeries.C (C a) := eval₂Hom_C _ _ _

private theorem grade_poly (v : R) (n : ℕ) (hn : n ≠ 0) :
    grade (poly v n) = -Raw.geom 1 1 (X 2 - 2 * X 4)
      (Raw.column (C v) 1 (X 3) (X 0) (X 1) (X 4) n) := by
  have hz : grade (R := R) ∘ (![1,X 5,X 2 - 2*X 4] : Fin 3 → Vars R) =
      ![1,PowerSeries.X,PowerSeries.X * PowerSeries.C (X 2 - 2 * X 4)] := by
    funext i
    fin_cases i <;> simp [grade_X, axis, map_ofNat]
    ring
  rw [poly, ite_eq_right hn, map_neg, map_eval, hz, map_column, grade_C, map_one,
    grade_X, grade_X, grade_X, grade_X, Raw.geom, ← eval_comp_map, RingHom.comp_apply,
    map_column]
  simp [axis, eval_amplitude]

/-- The common degree recovers the last exponent, so one can set ρ = 1 in
the signed series while reading the five visible exponents. -/
theorem last (K : Type*) [NormedField K] [CharZero K] (n : ℕ) (d : Exp) :
    PowerSeries.coeff n (Decay.expand (F K d)) = (n:K)/6 *
      (PowerSeries.coeff n (Explicit.full (R := Vars K) 1 (X 3) 1
        (X 2 - 2 * X 4) (X 0) (X 1) (X 4) (mass d))).coeff (restore d) := by
  rw [F_coeff _ (Raw.scalarOver _)]
  by_cases hn : n = 0
  · simp [hn, poly]
  have hv : 2 * C ((2:K)⁻¹) = (1 : Vars K) := by
    rw [← map_ofNat C 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h := Raw.scalar_lift (Raw.scalarLaw (FractionRing (Vars K)))
    (algebraMap (Vars K) _) (IsFractionRing.injective _ _)
    (C ((2:K)⁻¹)) 1 (X 3) 1 (X 2 - 2 * X 4) (X 0) (X 1) (X 4) 1 hv one_ne_zero
    n (mass d) (Nat.pos_of_ne_zero hn)
  simp only [one_mul] at h
  have he := congrArg (fun p : Vars K => p.coeff (restore d)) h
  rw [← map_natCast (C : K →+* Vars K) n, ← map_ofNat (C : K →+* Vars K) 6,
    ← map_neg, coeff_C_mul, coeff_C_mul] at he
  rw [← grade_coeff _ d, grade_poly _ _ hn, map_neg, MvPolynomial.coeff_neg]
  linear_combination -he / 6

end Turns.Reversal.Straight.Taylor
