import Turns.ReversalStraightTaylorTrace

/-!
# Uniform finite support after collecting a six-variable coefficient

Marking the five variables other than B with a common indeterminate
places each mixed column in its own homogeneous degree. This bounds
the three mixed indices by a number depending only on the six-variable
exponent, independently of the pressure order.
-/

noncomputable section
namespace Turns.Reversal.Straight.Taylor
open ReversalMixed MvPolynomial

variable {R S σ : Type*} [CommRing R] [CommRing S]

private def mark (w : σ → R) : MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i ↦ C (w i) * X i)

private theorem mark_X (w : σ → R) (i : σ) :
    mark w (X i) = C (w i) * X i := eval₂Hom_X' _ _ _

private theorem mark_C (w : σ → R) (a : R) :
    mark w (C a) = C a := eval₂Hom_C _ _ _

private theorem coeff_mark [Fintype σ] (w : σ → R) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) :
    (mark w p).coeff d = (∏ i, w i ^ d i) * p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have hm : mark w (monomial e a) = C (∏ i, w i ^ e i) * monomial e a := by
      rw [mark, eval₂Hom_monomial, Finsupp.prod_pow, monomial_eq, Finsupp.prod_pow]
      simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [mul_left_comm]
    rw [hm, coeff_C_mul, coeff_monomial]
    split
    · subst e; rfl
    · simp
  | add p q hp hq =>
    simp [hp, hq, mul_add]

/-- Scaling the common amplitude is the same as scaling p, E, q. -/
private theorem amplitude_column (v M B P E Q t : R) (n : ℕ) :
    mark ![t,1,1] (Raw.column v M B P E Q n) =
      Raw.column v M B (t*P) (t*E) (t*Q) n := by
  have h (j : Fin 6) : mark ![t,1,1] (Raw.chart v M B P E Q j) =
      Raw.chart v M B (t*P) (t*E) (t*Q) j := by
    fin_cases j <;> simp [Raw.chart, mark_X, mark_C] <;> ring
  rw [Raw.column, Raw.column, map_mul, mark_C, Raw.normalize, Raw.normalize, map_sum]
  refine congrArg (fun u ↦ C v * u) (Finset.sum_congr rfl fun d _ ↦ ?_)
  rw [map_mul, map_mul, mark_C, map_pow, mark_X]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_one, one_mul, Finsupp.prod, map_prod, map_pow, h]

/-- Contribution of one triple (common amplitude, radial order, ℓ). -/
def contribution (v : R) (n : ℕ) (i : Raw.Ind) : MvPolynomial (Fin 6) R :=
  X 5 ^ i.2.1 * (X 2 - 2 * X 4)^i.2.2 *
    (Raw.column (C v) 1 (X 3) (X 0) (X 1) (X 4) n).coeff (Raw.equiv i)

theorem map_contribution (f : R →+* S) (v : R) (n : ℕ) (i : Raw.Ind) :
    MvPolynomial.map f (contribution v n i) = contribution (f v) n i := by
  rw [contribution, map_mul, ← coeff_map, map_column, contribution]
  simp

private def marks (z : R) (j : Fin 6) : R := if j = 3 then 1 else z

private theorem mark_mixed (v z : R) (n : ℕ) (i : Raw.Ind) :
    let p := Raw.column (C v) 1 (X 3) (X 0) (X 1) (X 4) n
    mark (marks z) (p.coeff (Raw.equiv i)) = C z ^ i.1 * p.coeff (Raw.equiv i) := by
  dsimp only
  rw [← coeff_map, map_column, mark_C, map_one, mark_X, mark_X, mark_X, mark_X]
  have h3 : marks z 3 = 1 := rfl
  have h0 : marks z 0 = z := rfl
  have h1 : marks z 1 = z := rfl
  have h4 : marks z 4 = z := rfl
  rw [h3, map_one, one_mul, h0, h1, h4, ← amplitude_column, coeff_mark, Fin.prod_univ_three]
  rw [show (![C z,1,1] : Fin 3 → MvPolynomial (Fin 6) R) 0 = C z from rfl,
    show (![C z,1,1] : Fin 3 → MvPolynomial (Fin 6) R) 1 = 1 from rfl,
    show (![C z,1,1] : Fin 3 → MvPolynomial (Fin 6) R) 2 = 1 from rfl,
    one_pow, one_pow, mul_one, mul_one]
  rfl

private theorem mark_contribution (v z : R) (n : ℕ) (i : Raw.Ind) :
    mark (marks z) (contribution v n i) =
      C (z^(i.1+i.2.1+i.2.2)) * contribution v n i := by
  have h : mark (marks z) (X 2 - 2*X 4) = C z * (X 2 - 2*X 4) := by
    rw [map_sub, map_mul, map_ofNat, mark_X, mark_X, show marks z 2 = z by rfl,
      show marks z 4 = z by rfl]
    ring
  rw [contribution, map_mul, mark_mixed, map_mul, map_pow, map_pow, h, mark_X,
    show marks z 5 = z by rfl, map_pow, pow_add, pow_add, mul_pow, mul_pow]
  ring

/-- Total order of the five marked variables. -/
def mass (d : Exp) : ℕ := ∑ j, if j = 3 then 0 else d j

private theorem marked_coeff (p : MvPolynomial (Fin 6) R) (z : R) (d : Exp) :
    (mark (marks z) p).coeff (Finsupp.equivFunOnFinite.symm d) =
    z^mass d * p.coeff (Finsupp.equivFunOnFinite.symm d) := by
  rw [coeff_mark, mass, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change marks z j ^ d j = _
  by_cases hj : j = 3 <;> simp [marks,hj]

/-- No assumption that R is infinite or reduced is used. The equality
of marked degrees follows over R[t] by comparing coefficients. -/
theorem contribution_degree (v : R) (n : ℕ) (i : Raw.Ind) (d : Exp)
    (hd : (contribution v n i).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0) :
    i.1 + i.2.1 + i.2.2 = mass d := by
  have h := marked_coeff (contribution (Polynomial.C v) n i) Polynomial.X d
  rw [mark_contribution, coeff_C_mul, ← map_contribution, coeff_map, mul_comm,
    mul_comm (Polynomial.X^mass d)] at h
  have he := congrArg (fun p : Polynomial R ↦ p.coeff (mass d)) h
  rw [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at he
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at he
  exact hd he.symm

/-- Exact shell of indices. In particular its size does not grow with
the pressure order n. -/
def box (d : Exp) : Finset Raw.Ind :=
  (Finset.range (mass d+1) ×ˢ Finset.range (mass d+1) ×ˢ Finset.range (mass d+1)).filter
    (fun i ↦ i.1 + i.2.1 + i.2.2 = mass d)

theorem mem_box (d : Exp) (i : Raw.Ind) :
    i ∈ box d ↔ i.1 + i.2.1 + i.2.2 = mass d := by
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private def indices (v : R) (n : ℕ) : Finset Raw.Ind :=
  (Raw.column (C v : MvPolynomial (Fin 6) R) 1 (X 3) (X 0) (X 1) (X 4) n).support.map Raw.equiv.symm.toEmbedding

private theorem outside_indices (v : R) (n : ℕ) (i : Raw.Ind) (hi : i ∉ indices v n) :
    contribution v n i = 0 := by
  let p := Raw.column (C v : MvPolynomial (Fin 6) R) 1 (X 3) (X 0) (X 1) (X 4) n
  have h : Raw.equiv i ∉ p.support :=
    fun h ↦ hi (Finset.mem_map.mpr ⟨_,h,Raw.equiv.symm_apply_apply i⟩)
  rw [contribution, notMem_support_iff.mp h, mul_zero]

private theorem poly_indices (v : R) (n : ℕ) (hn : n ≠ 0) :
    poly v n = -∑ i ∈ indices v n, contribution v n i := by
  rw [poly, ite_eq_right hn, eval_eq, indices, Finset.sum_map]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let y : Fin 3 → MvPolynomial (Fin 6) R := ![1, X 5, X 2 - 2*X 4]
  have hprod : ∏ i ∈ d.support, y i ^ d i = ∏ i, y i ^ d i := Finsupp.prod_pow d y
  unfold y at hprod
  rw [contribution, Equiv.toEmbedding_apply, Raw.equiv.apply_symm_apply,
    hprod, Fin.prod_univ_three, mul_comm, show
      (![1, X 5, X 2 - 2*X 4] : Fin 3 → MvPolynomial (Fin 6) R) 0 = 1 from rfl, one_pow, one_mul]
  rfl

/-- In a fixed exponent d the trace reduces to the same finite sum,
uniformly in all positive pressure degrees. -/
theorem coeff_sum (v : R) (n : ℕ) (hn : n ≠ 0) (d : Exp) :
    (poly v n).coeff (Finsupp.equivFunOnFinite.symm d) =
      -∑ i ∈ box d, ((X 5 : MvPolynomial (Fin 6) R) ^ i.2.1 * (X 2 - 2*X 4)^i.2.2 *
        (Raw.column (C v) 1 (X 3) (X 0) (X 1) (X 4) n).coeff (Raw.equiv i)).coeff
        (Finsupp.equivFunOnFinite.symm d) := by
  rw [poly_indices _ _ hn, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    MvPolynomial.coeff_sum]
  apply congrArg Neg.neg
  let F := fun i ↦ (contribution v n i).coeff (Finsupp.equivFunOnFinite.symm d)
  change ∑ i ∈ indices v n, F i = ∑ i ∈ box d, F i
  calc
    _ = ∑ i ∈ indices v n ∪ box d, F i := by
      refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
      simp [F, outside_indices v n i hi]
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
      by_contra h
      exact hi ((mem_box d i).mpr (contribution_degree v n i d h))

/-- The same decomposition also covers the zero coefficient. -/
theorem coeff_sum_all (v : R) (n : ℕ) (d : Exp) :
    (poly v n).coeff (Finsupp.equivFunOnFinite.symm d) =
      -∑ i ∈ box d, (contribution v n i).coeff (Finsupp.equivFunOnFinite.symm d) := by
  by_cases hn : n = 0
  · simp [hn, poly, contribution, Raw.column, Raw.normalize, Poles.RepeatWalk.integral]
  · exact coeff_sum v n hn d

end Turns.Reversal.Straight.Taylor
