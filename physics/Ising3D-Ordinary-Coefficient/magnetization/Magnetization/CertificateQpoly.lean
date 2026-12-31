import Ising.PaperII.Results.Definitions.Model

/-!
# Complex-temperature specialization of the finite graph polynomial

Evaluation in the temperature variable commutes with taking the coefficients
of the activity logarithmic derivative. This holds even when specialization
lowers the degree of the activity polynomial.
-/

noncomputable section

namespace Magnetization.Certificate.Outer

open Polynomial IsingGalois
open scoped PowerSeries

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The upstream polynomial in the activity variable, at complex temperature Y. -/
def specialized (Y : ℂ) : ℂ[X] :=
  (Qpoly G).map (eval₂RingHom (Int.castRingHom ℂ) Y)

theorem Qpoly_coeff_zero : (Qpoly G).coeff 0 = 1 := by
  rw [Qpoly, finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hS (Finset.card_eq_zero.mp h.symm))]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem specialized_coeff_zero (Y : ℂ) : (specialized G Y).coeff 0 = 1 := by
  rw [specialized, coeff_map, Qpoly_coeff_zero, map_one]

theorem specialized_natDegree_le (Y : ℂ) :
    (specialized G Y).natDegree ≤ Fintype.card V := by
  unfold specialized Qpoly
  refine natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun S _ => ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Finset.card_le_univ S)

/-- Naturality of the logarithmic derivative for a polynomial with constant
coefficient one. Its power series inverse is unique. -/
theorem logDerivCoeff_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (Q : R[X]) (hQ : Q.coeff 0 = 1) (j : ℕ) :
    logDerivCoeff (Q.map f) j = f (logDerivCoeff Q j) := by
  have hi : PowerSeries.map f (PowerSeries.invOfUnit (Q : R⟦X⟧) 1) =
      PowerSeries.invOfUnit (Q.map f : S⟦X⟧) 1 := by
    refine left_inv_eq_right_inv ?_ (PowerSeries.mul_invOfUnit (Q.map f : S⟦X⟧) 1 ?_)
    · rw [polynomial_map_coe, ← _root_.map_mul, PowerSeries.invOfUnit_mul _ _ hQ, map_one]
    · rw [constantCoeff_coe, coeff_map, hQ, map_one, Units.val_one]
  rw [logDerivCoeff, logDerivCoeff, ← PowerSeries.coeff_map, _root_.map_mul (PowerSeries.map f),
    ← polynomial_map_coe, Polynomial.map_mul, Polynomial.map_X, derivative_map, hi]

theorem specialized_logDerivCoeff (Y : ℂ) (j : ℕ) :
    logDerivCoeff (specialized G Y) j =
      (eval₂RingHom (Int.castRingHom ℂ) Y) (logDerivCoeff (Qpoly G) j) :=
  logDerivCoeff_map _ _ (Qpoly_coeff_zero G) j

end Magnetization.Certificate.Outer
