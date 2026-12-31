import Turns.ReversalPolesBridgeMarkMonomial
import Turns.ReversalPolesSpatialPeek
import Turns.ReversalPolesSpatialInactiveBase

/-!
# Reading a monomial of the marked expansion

The height counts all parameters other than the radial one. Their powers
are retained by the coefficient monomial after the height is extracted.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries
open scoped LaurentPolynomial

variable (K : Type*) [CommRing K]

theorem markParam_castSucc (i : Fin 5) : markParam K i.castSucc = C (param K i) := by
  rw [markParam,dite_eq_left (show i.castSucc.val < 5 from i.isLt)]
  rfl

theorem markParam_last : markParam K 5 = X := by
  rw [markParam,dite_eq_right (by decide)]

theorem markParam_prod (b : Exp) :
    (∏ i, markParam K i ^ b i) =
      C (HahnSeries.single (2*height b) (ProjectionMoments.const
        (MvPolynomial.monomial (cutIndex b) (1:K)))) * X ^ b 5 := by
  rw [Fin.prod_univ_castSucc,show Fin.last 5 = 5 by rfl,markParam_last,
    MvPolynomial.monomial_eq,Finsupp.prod_pow,map_one,one_mul]
  simp only [markParam_castSucc,← map_pow C,← map_prod C,Fin.prod_univ_five,
    cutIndex,Finsupp.equivFunOnFinite_symm_apply_apply,param,ProjectionMoments.const,
    HahnSeries.single_pow,HahnSeries.single_mul_single,AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single,smul_zero,zero_add]
  have he : b (0 : Fin 5).castSucc • (2:ℤ) + b (1 : Fin 5).castSucc • (2:ℤ) +
      b (2 : Fin 5).castSucc • (2:ℤ) + b (3 : Fin 5).castSucc • (2:ℤ) +
      b (4 : Fin 5).castSucc • (2:ℤ) = 2*height b := by
    change b 0 • (2:ℤ) + b 1 • (2:ℤ) + b 2 • (2:ℤ) + b 3 • (2:ℤ) + b 4 • (2:ℤ) = _
    simp only [height,nsmul_eq_mul]
    ring
  rw [he]

theorem markEval_mono (m : ℕ) (u : Mark.Deg) (e : ProjectionMoments.Exponents) (z : ℤ) (a : K) :
    markEval K m (AddMonoidAlgebra.single u (AddMonoidAlgebra.single e
      (LaurentPolynomial.C a * LaurentPolynomial.T z))) =
      mono u e z a (axes K m u) := by
  rw [markEval_single,markPhase_monomial,markParam_prod,
    mul_right_comm _ (X ^ u.1 5),←mul_assoc,←mul_assoc,←map_mul C,←map_mul C,
    HahnSeries.single_mul_single,ProjectionMoments.const,
    AddMonoidAlgebra.single_mul_single,add_zero,MvPolynomial.C_mul_monomial,mul_one,
    show 2*z+e.1+e.2.1+e.2.2+2*height u.1 = stamp u e z from by unfold stamp; ring]
  rfl

end Turns.Reversal.Straight.Flux
