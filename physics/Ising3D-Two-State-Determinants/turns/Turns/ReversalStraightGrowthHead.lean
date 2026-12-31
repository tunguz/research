import Turns.ReversalStraightGrowthTop

/-! # Passing to the leading face before projecting axes -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset MvPolynomial
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K]

def leading (K : Type*) [CommRing K] (f : Ring K) : MvPolynomial (Fin 16) K :=
  ∑ u ∈ f.coeff.support, monomial u (head (wd u) (f.coeff u))

theorem leading_coeff (f : Ring K) (u : Index) :
    (leading K f).coeff u = head (wd u) (f.coeff u) := by
  rw [leading,coeff_sum]
  simp only [coeff_monomial,sum_ite_eq']
  split
  · rfl
  · rename_i hu
    rw [Finsupp.notMem_support_iff.mp hu,head_zero]

theorem leading_add (f g : Ring K) :
    leading K (f+g) = leading K f + leading K g := by
  ext u
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,leading_coeff,head_add]

theorem Good.leading_mul {f g : Ring K} (h : Good f) (j : Good g) :
    leading K (f*g) = leading K f * leading K g := by
  ext u
  rw [leading_coeff,coeff_mul,coeff_mul,head_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [leading_coeff,leading_coeff,← Finset.HasAntidiagonal.mem_antidiagonal.mp hij,
    wd_add,(h _).head_mul (j _)]

theorem leading_c (a : K[T;T⁻¹]) : leading K (C a) = C (head 0 a) := by
  ext u
  rw [leading_coeff,coeff_C,coeff_C]
  split
  · subst u
    simp [wd]
  · rw [head_zero]

def leadingHom (K : Type*) [CommRing K] : good K →+* MvPolynomial (Fin 16) K where
  toFun f := leading K f.val
  map_zero' := by
    change leading K 0 = 0
    ext u
    rw [leading_coeff]
    exact head_zero _
  map_one' := by
    change leading K 1 = 1
    have h := leading_c (LaurentPolynomial.C (1:K))
    rw [head_const] at h
    simpa using h
  map_add' f g := leading_add f.val g.val
  map_mul' f g := Good.leading_mul f.property g.property


theorem leading_x (i : Fin 16) :
    leading K (X i) = if wd (Finsupp.single i 1) = 0 then X i else 0 := by
  ext u
  rw [leading_coeff,coeff_X]
  split
  · subst u
    split
    · rename_i h
      rw [h,coeff_X,ite_eq_left rfl]
      simpa using head_const (1:K)
    · rename_i h
      exact Cut.one.head_zero (by omega)
  · rename_i hu
    rw [head_zero]
    split
    · rw [coeff_X,ite_eq_right hu]
    · rfl

theorem leading_yx (i : Fin 16) (hi : wd (Finsupp.single i 1) = 1) :
    leading K (C (Y K) * X i) = X i := by
  ext u
  rw [leading_coeff,coeff_C_mul,coeff_X,coeff_X]
  split
  · subst u
    rw [hi,mul_one,head_Y]
  · rw [mul_zero,head_zero]

theorem leading_ratio : leading K (ratio K) = 1 := by
  rw [ratio,← map_neg,leading_c]
  have h : head 0 (-(Y K * LaurentPolynomial.T (-1))) = 1 := by
    rw [Y,sub_mul,one_mul,← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,
      neg_sub,head_sub,Cut.head_zero (Cut.term (-1)) (by decide),sub_zero]
    simpa using head_const (1:K)
  rw [h,map_one]

end Turns.Reversal.Straight.Infinity.Jet
