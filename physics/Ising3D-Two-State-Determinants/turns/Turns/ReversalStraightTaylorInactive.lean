import Turns.ReversalProjectionMoments
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite inactive-axis windows and the analytic moment

Substitute a = t² and w = t(u + u⁻¹). Up to degree strictly below N,
the truncated inverse agrees with the opposite pair of rays. At even
degree 2n the projection is the binomially weighted sum over i+j=n.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open ProjectionMoments PowerSeries Finset
open LaurentPolynomial (T)

variable (R : Type*) [CommRing R]

def inactivePoly (v z N : ℕ) : MvPolynomial (Fin 2) R :=
  (1 + MvPolynomial.X 0 - MvPolynomial.X 1)^v *
    (∑ k ∈ range N, (MvPolynomial.X 1 - MvPolynomial.X 0)^k)^z

private def phase : LaurentPolynomial R := T 1 + T (-1)

private theorem central (j : ℕ) :
    (phase R ^ (2*j)).coeff 0 = ((2*j).choose j : R) := by
  rw [phase, add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h (k : ℕ) :
      (T 1 ^ k * T (-1) ^ (2*j-k) * ((2*j).choose k : LaurentPolynomial R)).coeff 0 =
        if ((k : ℤ) - (↑(2*j-k) : ℤ)) = 0 then ((2*j).choose k : R) else 0 := by
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
      mul_one, mul_neg_one, ← sub_eq_add_neg, mul_comm,
      ← map_natCast (LaurentPolynomial.C (R:=R)),
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  simp only [h]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega)]
  · intro k hk hne
    rw [mem_range] at hk
    exact ite_eq_right (by omega)

private def wSeries : PowerSeries (LaurentPolynomial R) := C (phase R) * X

private def substPair :
    MvPolynomial (Fin 2) R →+* PowerSeries (LaurentPolynomial R) :=
  MvPolynomial.eval₂Hom (C.comp LaurentPolynomial.C) ![X^2, wSeries R]

private theorem subst_monomial (d : Fin 2 →₀ ℕ) (r : R) :
    substPair R (MvPolynomial.monomial d r) =
      C (LaurentPolynomial.C r * (phase R)^(d 1)) * X ^ (2*d 0+d 1) := by
  rw [substPair, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow, Fin.prod_univ_two]
  change C (LaurentPolynomial.C r) * ((X^2)^d 0 * (C (phase R) * X)^d 1) = _
  rw [mul_pow, ← pow_mul, pow_add, map_mul, map_pow]
  ring

private def pairKey (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i,2*j]

private theorem central_monomial (n i j : ℕ) (h : i + j = n) (r : R) :
    Axis.ctCoeff (2*n) (substPair R (MvPolynomial.monomial (pairKey i j) r)) =
      r * ((2*j).choose j : R) := by
  rw [Axis.ctCoeff, subst_monomial, coeff_C_mul_X_pow]
  have hi : pairKey i j 0 = i := rfl
  have hj : pairKey i j 1 = 2*j := rfl
  rw [hi, hj, ite_eq_left (by omega), ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.coeff_single_zero_mul, central]

private theorem pairKey_inj (i j i' j' : ℕ)
    (he : pairKey i j = pairKey i' j') : i = i' ∧ j = j' := by
  have h₀ : i = i' := DFunLike.congr_fun he 0
  have h₁ : 2*j = 2*j' := DFunLike.congr_fun he 1
  exact ⟨h₀, by omega⟩

private theorem ct_subst (g : MvPolynomial (Fin 2) R) (n : ℕ) :
    (∑ ij ∈ antidiagonal n, g.coeff (pairKey ij.1 ij.2) *
      ((2*ij.2).choose ij.2 : R)) =
      Axis.ctCoeff (2*n) (substPair R g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases h : 2 * d 0 + d 1 = 2*n
    · let i := d 0
      let j := d 1 / 2
      have hij : i + j = n := by dsimp [i,j]; omega
      have hd : d = pairKey i j := by
        apply Finsupp.ext
        intro k
        fin_cases k
        · change d 0 = i
          rfl
        · change d 1 = 2*j
          dsimp [j]
          omega
      rw [hd, central_monomial R n i j hij, sum_eq_single_of_mem (i,j) (mem_antidiagonal.mpr hij)]
      · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · rintro ⟨i',j'⟩ _ hne
        have hdiff : pairKey i j ≠ pairKey i' j' := by
          intro he
          obtain ⟨rfl, rfl⟩ := pairKey_inj _ _ _ _ he
          exact hne rfl
        rw [MvPolynomial.coeff_monomial, ite_eq_right hdiff, zero_mul]
    · rw [Axis.ctCoeff, subst_monomial, coeff_C_mul_X_pow, ite_eq_right (Ne.symm h),
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      apply sum_eq_zero
      rintro ⟨i,j⟩ hij
      have hdiff : d ≠ pairKey i j := by
        intro he
        apply h
        rw [he]
        change 2*i + 2*j = 2*n
        rw [← mul_add, mem_antidiagonal.mp hij]
      rw [MvPolynomial.coeff_monomial, ite_eq_right hdiff, zero_mul]
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib,
      hp, hq, Axis.ctCoeff, map_add]

private def remainder : PowerSeries (LaurentPolynomial R) := wSeries R - X^2

private theorem symPhase_remainder (v : ℕ) :
    symPhase R ↑v = (1 - remainder R)^v := by
  have h : C (T 1) * C (T (-1)) = (1 : PowerSeries (LaurentPolynomial R)) := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  rw [symPhase_nat]
  apply congrArg (fun p : PowerSeries (LaurentPolynomial R) ↦ p^v)
  rw [remainder, wSeries, phase, map_add]
  linear_combination X^2*h

private theorem subst_inactive (v z N : ℕ) :
    substPair R (inactivePoly R v z N) =
      symPhase R ((v : ℤ) - z) * (1 - remainder R ^ N)^z := by
  have ha : substPair R (MvPolynomial.X 0) = X^2 :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hw : substPair R (MvPolynomial.X 1) = wSeries R :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hp : (1 - remainder R)^v =
      symPhase R ((v:ℤ) - z) * (1 - remainder R)^z := by
    rw [← symPhase_remainder, ← symPhase_remainder, ← symPhase_add, sub_add_cancel]
  simp only [inactivePoly, map_mul, map_sum, map_pow, map_sub, map_add, map_one, ha, hw]
  rw [show 1+X^2-wSeries R = 1 - remainder R from by rw [remainder]; ring,
    hp, mul_assoc, ← mul_pow, ← mul_neg_geom_sum]
  rfl

private theorem same_window {A : Type*} [CommRing A] (u p : A⟦X⟧)
    (h : constantCoeff u = 0) (z m N : ℕ) (hN : m < N) :
    coeff m (p * (1 - u^N)^z) = coeff m p := by
  obtain ⟨s,hs⟩ := X_dvd_iff.mpr h
  have hdiv : X^N ∣ p - p * (1 - u^N)^z := by
    rw [← mul_one p, mul_assoc, one_mul, ← mul_sub]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (one_sub_dvd_one_sub_pow _ _)
    rw [sub_sub_cancel, hs, mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨g,hg⟩ := hdiv
  have hc := congrArg (coeff m) hg
  rw [map_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_eq_zero] at hc
  exact hc.symm

/-- A common geometric cutoff suffices throughout the entire window
2n < N, regardless of how often the inverse phase occurs. -/
theorem inactive_window (v z n N : ℕ) (hN : 2*n < N) :
    (∑ ij ∈ antidiagonal n, (inactivePoly R v z N).coeff
      (Finsupp.equivFunOnFinite.symm ![ij.1,2*ij.2]) * ((2*ij.2).choose ij.2 : R)) =
      coeff n (omegaSeries R ((v:ℤ)-z)) := by
  refine (ct_subst R _ n).trans ?_
  rw [subst_inactive, omegaSeries, coeff_mk, Axis.ctCoeff, Axis.ctCoeff,
    same_window _ _ (by simp [remainder, wSeries]) _ _ _ hN]

end Turns.Reversal.Straight.Infinity.Jet
