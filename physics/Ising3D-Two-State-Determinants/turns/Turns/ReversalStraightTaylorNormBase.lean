import Turns.ReversalStraightTaylorTrace
import Turns.ReversalRepeatTables
import Turns.ReversalPolesRHSColumn
import Turns.ReversalWalkSmall

/-! # Integral normalized norm polynomials of the straight chart -/
noncomputable section
namespace Turns.Reversal.Straight.Taylor
open Poles Poles.RepeatWalk ReversalMixed MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

def normPoly (v : R) (n : ℕ) : MvPolynomial (Fin 6) R :=
  eval ![1,X 5,X 2-2*X 4]
    (Raw.normalize n (normIntegral (C v) n) (Raw.chart (C v) 1 (X 3) (X 0) (X 1) (X 4)))

theorem map_normPoly (f : R →+* S) (v : R) (n : ℕ) :
    MvPolynomial.map f (normPoly v n) = normPoly (f v) n := by
  rw [normPoly,map_eval,map_normalize,map_normIntegral,RHS.map_chart,normPoly]
  have hz : MvPolynomial.map f ∘ (![1, X 5, X 2 - 2*X 4] : Fin 3 → MvPolynomial (Fin 6) R) =
      ![1, X 5, X 2 - 2*X 4] := by funext i; fin_cases i <;> simp
  simp only [hz,map_C,map_one,map_X]

theorem eval_normPoly (v : R) (n : ℕ) (a : Fin 6 → R) :
    eval a (normPoly v n) =
      eval ![1,a 5,a 2-2*a 4]
        (Raw.normalize n (normIntegral v n) (Raw.chart v 1 (a 3) (a 0) (a 1) (a 4))) := by
  rw [normPoly,map_eval,map_normalize,map_normIntegral,RHS.map_chart]
  have hz : eval a ∘ (![1, X 5, X 2 - 2*X 4] : Fin 3 → MvPolynomial (Fin 6) R) =
      ![1, a 5, a 2 - 2*a 4] := by funext i; fin_cases i <;> simp
  simp only [hz,eval_C,map_one,eval_X]

theorem normPoly_zero (v : R) : normPoly v 0 = 1 := by
  have hv : normIntegral (C v : MvPolynomial (Fin 6) R) 0 = 1 := by
    rw [normIntegral,mul_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      normPoint,LaurentNorm.normSeries_constant]
  rw [normPoly,hv]
  by_cases hR : Nontrivial R
  · let := hR
    simp [Raw.normalize]
  · have := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _

variable {K : Type*} [NormedField K]

theorem normPoly_integral [IsUltrametricDist K] (v : integers K) (hv : 2*v=1)
    (n : ℕ) (d : Exp) :
    ‖(normPoly ((2:K)⁻¹) n).coeff (Finsupp.equivFunOnFinite.symm d)‖ ≤ 1 := by
  have he : ((2:K)⁻¹) = (integers K).subtype v := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [map_mul,map_ofNat,map_one] using congrArg (integers K).subtype hv
  rw [he, ← map_normPoly, coeff_map]
  exact ((normPoly v n).coeff _).property

variable [CharZero K]

def normParams (a : Point K) (i : Fin 6) :=
  a 5 ^ Repeated.weight i * eval ![1,a 5,a 2-2*a 4]
    (Raw.chart (2:K)⁻¹ 1 (a 3) (a 0) (a 1) (a 4) i)

theorem eval_normPoly_mul (a : Point K) (n : ℕ) :
    a 5 ^ n * eval a (normPoly (2:K)⁻¹ n) =
      PowerSeries.coeff (2*n) (normPoint (2:K)⁻¹ (normParams a)) := by
  rw [eval_normPoly]
  have h := Raw.normalize_eval n (N K n)
    (Raw.chart (2:K)⁻¹ 1 (a 3) (a 0) (a 1) (a 4))
    (tensorNorm.weights n) ![1,a 5,a 2-2*a 4]
  change _ = eval (normParams a) (N K n) at h
  refine h.trans ?_
  rw [N,normIntegral,← PowerSeries.coeff_map,map_normPoint,eval_C]
  have he : eval (normParams a) ∘ X = normParams a := by funext i; simp
  rw [he]

end Turns.Reversal.Straight.Taylor
