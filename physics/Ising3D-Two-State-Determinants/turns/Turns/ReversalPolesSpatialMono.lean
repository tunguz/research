import Turns.ReversalPolesSpatialPeek

/-! # Reading marked monomials along a fixed ray

The finite range for the expansion index follows from its contribution
to the sixth parameter. For each allowed index, the active axes select
one phase, leaving exactly the passive phase average.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset ProjectionMoments Mark.Projection
open scoped PowerSeries LaurentPolynomial

variable {K : Type*} [CommRing K] {m : ℕ} {u : Mark.Deg}
    {A : LaurentSeries (Phase K)} {e : Exponents}

theorem height_eq {b d : Exp} (h : cutIndex b = cutIndex d) : height b = height d := by
  have h' := cutIndex_eq.mp h
  unfold height
  rw [show b 0 = d 0 from h' 0,show b 1 = d 1 from h' 1,
      show b 2 = d 2 from h' 2,show b 3 = d 3 from h' 3,show b 4 = d 4 from h' 4]

theorem mono_diag (hA : AxisRead m u A) (e : Exponents) (z : ℤ) (a : K)
    (n r j : ℕ) (b : Exp) :
    peek (mono u e z a A) j (pick n b r e) e b =
      if j = u.1 5 ∧ cutIndex u.1 = cutIndex b ∧ -(r:ℤ)+z ≤ n
      then a * PowerSeries.coeff ((n:ℤ)-(-(r:ℤ)+z)).toNat (ray K u) else 0 := by
  have hz : pick n b r e - stamp u e z =
      2*((n:ℤ)-(-(r:ℤ)+z) + height b - height u.1) := by
    unfold pick stamp height
    ring
  rw [mono_peek,neg_add_cancel,hz,hA.coeff]
  by_cases hd : cutIndex u.1 = cutIndex b
  · rw [height_eq hd,add_sub_cancel_right]
    by_cases hj : j = u.1 5
    · by_cases hr : -(r:ℤ)+z ≤ n
      · rw [ite_eq_left hj,ite_eq_left (sub_nonneg.mpr hr),ite_eq_left ⟨hj,hd,hr⟩,mul_comm,
          MvPolynomial.C_mul_monomial,MvPolynomial.coeff_monomial,ite_eq_left hd,mul_comm]
      · simp [hj,hr]
    · simp [hj]
  · simp only [hd,false_and,and_false,ite_false]
    split
    · split
      · rw [mul_comm,MvPolynomial.C_mul_monomial,MvPolynomial.coeff_monomial,ite_eq_right hd]
      · simp
    · rfl

theorem mono_finsum (hA : AxisRead m u A) (he : passive m e) (z : ℤ) (a : K)
    (n r : ℕ) (b : Exp) :
    ∑ᶠ d : Exponents, slice m b n (mono u e z a A) r d =
      slice m b n (mono u e z a A) r e := by
  apply finsum_eq_single
  intro d hd
  by_cases hp : passive m d
  · have hne : -e+d ≠ 0 := fun h => hd (neg_add_eq_zero.mp h).symm
    simp [slice,hp,mono_peek,hA.zero _ (passive_sub he hp) hne]
  · simp [slice,hp]

theorem mono_term (hA : AxisRead m u A) (he : passive m e) (z : ℤ) (a : K)
    (n r : ℕ) (b : Exp) :
    (if 2*r ≤ b 5 then ∑ᶠ d : Exponents, slice m b n (mono u e z a A) r d else 0) =
    if (bump r).1 + u.1 = b then Mark.Projection.read n (ray K u)
      (multiplier K m r e * (LaurentPolynomial.C a * LaurentPolynomial.T z)) else 0 := by
  simp only [bump_iff]
  rw [mono_finsum hA he,slice,ite_eq_left he,mono_diag hA,multiplier,
      mul_comm (LaurentPolynomial.T (-(r:ℤ))),mul_mul_mul_comm,← map_mul,
      ← LaurentPolynomial.T_add,read_mono]
  by_cases hr : 2*r ≤ b 5
  · have hj : b 5 - 2*r = u.1 5 ↔ 2*r + u.1 5 = b 5 := by omega
    by_cases hp : 2*r + u.1 5 = b 5 ∧ cutIndex u.1 = cutIndex b
    · simp [hr,hj,hp.1,hp.2,mul_ite,mul_assoc]
    · simp only [hr,ite_true,hj,← and_assoc,hp,false_and,ite_false,mul_zero]
  · have hj : ¬2*r + u.1 5 = b 5 := by omega
    simp [hr,hj]

theorem mono_ct (hA : AxisRead m u A) (he : passive m e) (z : ℤ) (a : K)
    (n N : ℕ) (b : Exp) (hn : b 5 < N) :
    ct m b n (mono u e z a A) =
      ∑ r ∈ range N, if (bump r).1 + u.1 = b then Mark.Projection.read n (ray K u)
        (multiplier K m r e * (LaurentPolynomial.C a * LaurentPolynomial.T z)) else 0 := by
  rw [ct_apply,Flux.read]
  simp_rw [mono_term hA he]
  apply Finset.sum_subset (range_mono hn)
  intro r _ hr
  simp only [bump_iff]
  simp only [mem_range] at hr
  exact ite_eq_right (fun h => by omega)

end Turns.Reversal.Straight.Flux
