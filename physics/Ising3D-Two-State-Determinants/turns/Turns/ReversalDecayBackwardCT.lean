import Turns.ReversalDecayBackward
import Turns.ReversalDecayMomentCT
import Turns.ReversalWalkTensorSymbol
import Turns.AxisMoments

/-!
# Lift the shifted pairs to the three-axis determinant expression

At t-degree n, each Fourier coefficient is an element of the group
algebra of the cubic lattice. We extract the origin after adjoining all
three pairs of rays, then apply the backwards argument to the resulting
series in t². The shifts come from actual powers of the six ray weights.
-/

noncomputable section
namespace Turns.Decay.Backward

open PowerSeries Walk ReversalTensor
variable {R : Type*} [CommRing R]

private abbrev Triple (R : Type*) [CommRing R] :=
  LaurentPolynomial (LaurentPolynomial (LaurentPolynomial R))

section Nest
open AddMonoidAlgebra

private def embed : R →+* Triple R :=
  LaurentPolynomial.C.comp (LaurentPolynomial.C.comp LaurentPolynomial.C)

private def phases : Multiplicative Walk.Site →* Triple R where
  toFun x := single (x.toAdd 0) (single (x.toAdd 1) (single (x.toAdd 2) 1))
  map_one' := rfl
  map_mul' x y := by simp only [single_mul_single, Pi.add_apply, one_mul, toAdd_mul]

private def nest : Walk.Laurent R →+* Triple R :=
  liftNCRingHom embed phases (fun x y => mul_comm (embed x) (phases y))

private theorem nest_single (v : Walk.Site) (a : R) :
    nest (single v a) = single (v 0) (single (v 1) (single (v 2) a)) := by
  erw [nest, liftNCRingHom_single]
  change single 0 (single 0 (single 0 a)) *
    single (v 0) (single (v 1) (single (v 2) 1)) = _
  simp only [single_mul_single, zero_add, mul_one]

private theorem project_nest (p : Walk.Laurent R) :
    (((nest p).coeff 0).coeff 0).coeff 0 = p.coeff 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [nest_single]
    have he : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl, rfl⟩
      · intro h
        funext i
        fin_cases i <;> simp [h]
    by_cases hx : v 0 = 0 <;> by_cases hy : v 1 = 0 <;> by_cases hz : v 2 = 0 <;>
      simp [-LaurentPolynomial.single_eq_C_mul_T, coeff_single, Finsupp.single_apply, he, hx, hy, hz]

private def inj (i : Fin 3) : LaurentPolynomial R →+* Triple R :=
  let e := (LaurentPolynomial.C (R := LaurentPolynomial R)).comp LaurentPolynomial.C
  ![AddMonoidAlgebra.mapRingHom ℤ e,
    LaurentPolynomial.C.comp (AddMonoidAlgebra.mapRingHom ℤ LaurentPolynomial.C),
    LaurentPolynomial.C.comp LaurentPolynomial.C] i

/-- Substitute t z_u for the one-axis variable. -/
def substitute (i : Fin 3) (b : Bool) : R⟦X⟧ →+* (Walk.Laurent R)⟦X⟧ :=
  (rescale (single (step (i,b)) 1)).comp (PowerSeries.map singleZeroRingHom)

theorem substitute_X (i : Fin 3) (b : Bool) :
    substitute i b (X : R⟦X⟧) = weight b i := by
  rw [substitute, RingHom.comp_apply, map_X, rescale_X, weight, mul_comm]

theorem substitute_C (i : Fin 3) (b : Bool) (r : R) :
    substitute i b (C r) = ReversalTensor.scalar r := by
  rw [substitute, RingHom.comp_apply, map_C]
  change _ = C (singleZeroRingHom r)
  ext1 n
  rw [coeff_rescale, coeff_C]
  split_ifs with hn <;> simp [hn]

private theorem nest_substitute (i : Fin 3) (b : Bool) (f : R⟦X⟧) :
    PowerSeries.map nest (substitute i b f) =
      PowerSeries.map (inj i) (Axis.ray (if b then 1 else -1) f) := by
  ext1 n
  rw [PowerSeries.coeff_map, substitute, RingHom.comp_apply, coeff_rescale, PowerSeries.coeff_map,
    AddMonoidAlgebra.single_pow, one_pow]
  change nest (single (n • step (i,b)) 1 * single 0 (PowerSeries.coeff n f)) = _
  rw [single_mul_single, add_zero, one_mul, nest_single, PowerSeries.coeff_map, Axis.coeff_ray,
    ← LaurentPolynomial.single_eq_C_mul_T]
  fin_cases i <;> cases b <;>
    simp [-LaurentPolynomial.single_eq_C_mul_T, step, Pi.smul_apply,
      inj, mapRingHom_single, ← LaurentPolynomial.single_eq_C]

end Nest

private theorem ct_eq_nest (p : (Walk.Laurent R)⟦X⟧) :
    Moment.ct R p =
      Axis.projectAxis (Axis.projectAxis (Axis.projectAxis (PowerSeries.map nest p))) := by
  ext1 n
  simp only [Moment.ct, Axis.projectAxis, coeff_mk, Axis.ctCoeff, PowerSeries.coeff_map, project_nest]

private theorem product_eq_nest (h : Fin 3 → PowerSeries (LaurentPolynomial R)) :
    ∏ i, PowerSeries.map (inj i) (h i) =
      Axis.independentProduct (h 0) (h 1) (h 2) := by
  rw [Fin.prod_univ_three, Axis.independentProduct, map_mul, mul_assoc]
  simp [inj, PowerSeries.map_comp]

private theorem ct_pair (f g : R⟦X⟧) :
    Axis.projectAxis (Axis.ray 1 f * Axis.ray (-1) g) =
      PowerSeries.expand 2 two_ne_zero (pair f g) := by
  ext1 n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coeff_expand_mul, pair, coeff_mk, Axis.projectAxis, coeff_mk, Axis.ctCoeff_even_rays]
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega), Axis.projectAxis, coeff_mk,
      Axis.ctCoeff_odd_rays]

/-- At the origin each pair of positive and negative rays must take equal
numbers of steps, independently on the three axes. -/
theorem triple_product (f g : Fin 3 → R⟦X⟧) :
    Moment.ct R (∏ i, substitute i true (f i) * substitute i false (g i)) =
      PowerSeries.expand 2 two_ne_zero (∏ i, pair (f i) (g i)) := by
  rw [ct_eq_nest, map_prod]
  simp only [map_mul, nest_substitute, Bool.false_eq_true, ↓reduceIte]
  simp only [← map_mul, product_eq_nest, Axis.projectAxis_independentProduct, ct_pair]
  rw [Fin.prod_univ_three, mul_assoc, map_mul, map_mul]

/-- The unperturbed determinant. -/
def base (a d : R) : (Walk.Laurent R)⟦X⟧ :=
  straightProduct (scalar a) (scalar d) (weight true) (weight false)

theorem base_zero (a d : R) : constantCoeff (base a d) = 1 := by
  simp [base, straightProduct, straight, weight0]

theorem substitute_F (a d : R) (i : Fin 3) (b : Bool) :
    substitute i b (F a d) = straight (scalar a) (scalar d) (weight b i) := by
  simp only [F, straight, map_add, map_sub, map_mul, map_one, map_pow, substitute_C, substitute_X]

theorem inverse_base {a d : R} {H : R⟦X⟧} (hH : H * F a d = 1) :
    (∏ i : Fin 3, substitute i true H * substitute i false H) = invOfUnit (base a d) 1 := by
  have h : (∏ i : Fin 3, substitute i true H * substitute i false H) * base a d = 1 := by
    rw [base, straightProduct, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← substitute_F, ← substitute_F, mul_mul_mul_comm, ← map_mul, ← map_mul, hH,
      map_one, map_one, one_mul]
  exact left_inv_eq_right_inv h (mul_invOfUnit _ _ (base_zero a d))

/-- The numerator monomial before extracting the zero phase. -/
def Term.monomial (t : Term (Fin 3)) : (Walk.Laurent R)⟦X⟧ :=
  ∏ i : Fin 3, weight true i ^ t.r i * weight false i ^ t.s i

set_option maxHeartbeats 500000 in
/-- Shifted pairs represent the origin extraction for the Laurent
monomial divided by the j-th power of the unperturbed determinant. -/
theorem Term.constant_term (t : Term (Fin 3)) {a d : R} {H : R⟦X⟧} (hH : H * F a d = 1) :
    Moment.ct R (t.monomial * (invOfUnit (base a d) 1)^t.j) =
      PowerSeries.expand 2 two_ne_zero (t.series H) := by
  refine Eq.trans ?_ (triple_product (fun i ↦ X^(t.r i)*H^t.j) (fun i ↦ X^(t.s i)*H^t.j))
  apply congrArg (Moment.ct R)
  rw [monomial, ← inverse_base hH, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_mul, map_pow, substitute_X, mul_pow]
  exact mul_mul_mul_comm _ _ _ _

variable {α : Type*}

theorem ct_scalar_mul (r : R) (P : (Walk.Laurent R)⟦X⟧) :
    Moment.ct R (scalar r * P) = C r * Moment.ct R P := by
  change Moment.ct R (C (AddMonoidAlgebra.single 0 r) * P) = _
  ext1 n
  simp only [Moment.ct, coeff_mk, coeff_C_mul, AddMonoidAlgebra.coeff_single_zero_mul]

theorem ct_sum (s : Finset α) (P : α → (Walk.Laurent R)⟦X⟧) :
    Moment.ct R (∑ i ∈ s, P i) = ∑ i ∈ s, Moment.ct R (P i) := by
  ext1 n
  simp only [Moment.ct, coeff_mk, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

theorem ct_level {a d : R} {H : R⟦X⟧} (hH : H * F a d = 1)
    {s : Finset α} {j : ℕ} {w : α → R} {A : α → Term (Fin 3)}
    (hj : ∀ i ∈ s, (A i).j = j) :
    Moment.ct R ((∑ i ∈ s, scalar (w i) * (A i).monomial) * (invOfUnit (base a d) 1)^j) =
    PowerSeries.expand 2 two_ne_zero (level H s w A) := by
  rw [Finset.sum_mul, ct_sum, level, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mul_assoc, ct_scalar_mul, ← hj i hi, Term.constant_term _ hH, map_mul, expand_C]

/-- Full Laurent form of the backwards lemma. After a common scalar
clears the finitely many low-level denominators, `P j` is the weighted
j-th numerator, with each ray selected at most 2j times. Only the even
length coefficients enter this assertion, as in X = t². -/
theorem zero_of_laurent_levels {I : Ideal R} [IsHausdorff I R]
    {a d : R} (hd : IsUnit d)
    {s : ℕ → Finset α} {w : ℕ → α → R} {A : ℕ → α → Term (Fin 3)}
    {P : ℕ → (Walk.Laurent R)⟦X⟧} {f : R⟦X⟧} (hf : Decays I f) (hc : constantCoeff f = 0)
    (e : ℕ) (hw : ∀ j, ∀ i ∈ s j, w j i ∈ I ^ (j - e * (1 + Nat.log 3 j)))
    (hj : ∀ j, ∀ i ∈ s j, (A j i).j = j)
    (hP : ∀ j, P j = ∑ i ∈ s j, scalar (w j i) * (A j i).monomial)
    (he : ∀ n, HasAdicSum I
      (fun j ↦ coeff (2*n) (Moment.ct R (P j * (invOfUnit (base a d) 1)^j)))
      (coeff n f)) : f = 0 := by
  have hH : invOfUnit (F a d) 1 * F a d = 1 := invOfUnit_mul _ _ (by simp [F])
  apply zero_of_log_bound hd hH (A := A) hf hc e hw
  intro n
  simpa only [hP, ct_level hH (hj _), coeff_expand_mul] using he n

end Turns.Decay.Backward
