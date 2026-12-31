import Turns.ReversalStraightFluxQuot

/-! # Exact reciprocal identities in the quotient by the projection ideal -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open scoped LaurentPolynomial
open Filter Finset MvPolynomial
variable {K : Type*} [CommRing K]

namespace Flux

variable {m : ℕ} {x : Fin 3 → Ring K}

theorem ratio_eq (K : Type*) [CommRing K] :
    (1 - X 6) * ratio K = (1 : Ring K) + (C (Y K)*X 6 - 1)*C (LaurentPolynomial.T (-1)) := by
  have hh : Y K * LaurentPolynomial.T (-1) =
      (LaurentPolynomial.T (-1):K[T;T⁻¹]) - 1 := by
    rw [Y,sub_mul,one_mul,← LaurentPolynomial.T_add,show (1:ℤ) + -1 = 0 by decide,
      LaurentPolynomial.T_zero]
  have hc : (C (Y K)*C (LaurentPolynomial.T (-1)): Ring K) =
      C (LaurentPolynomial.T (-1)) - 1 := by
    rw [← map_mul,hh,map_sub,map_one]
  rw [ratio,map_mul]
  linear_combination -hc

theorem down_y (x : Fin 3 → Ring K) (m : ℕ) :
    down m x (C (C (Y K)*X 6)) = 1 := by
  rw [← map_one (down m x)]
  apply (Ideal.Quotient.eq (R:=Free K) (I := invisible m x)).mpr
  intro d n f
  filter_upwards with N
  rw [map_mul,map_sub,map_one,readAt_C]
  exact frontCoeff_Y m n d _

theorem down_v (x : Fin 3 → Ring K) (m : ℕ) (j : Fin 3) (h : j.val < m) :
    down m x (C (X (vi j) * X (zi j))) = 1 := by
  rw [← map_one (down m x)]
  apply (Ideal.Quotient.eq (R:=Free K) (I := invisible m x)).mpr
  intro d n f
  filter_upwards with N
  rw [map_mul,map_sub,map_one,readAt_C]
  exact frontCoeff_vi m n d _ j h

theorem down_ratio (x : Fin 3 → Ring K) (m : ℕ) :
    down m x (C ((1 - X 6) * ratio K)) = 1 := by
  rw [ratio_eq,map_add,map_mul,map_sub,map_one,map_add,map_mul,map_sub,down_y,map_one,
    sub_self,zero_mul,add_zero]

end Flux

end Turns.Reversal.Straight.Infinity.Jet
