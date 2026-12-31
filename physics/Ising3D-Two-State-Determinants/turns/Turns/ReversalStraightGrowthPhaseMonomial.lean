import Turns.ReversalStraightGrowthPhaseSign
import Turns.ReversalStraightGrowthPhaseWave

/-!
# Monomial bridge from sixteen variables to the exposed Euler coefficients

The inactive wave integral is evaluated first. The residual Laurent
monomial in the active variables carries its signed projection even when
the input has simultaneous positive and negative phase factors.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries LaurentNorm Boundary Boundary.Active ProjectionMoments
variable {K A : Type*} [CommRing K] [CommRing A]

private theorem splitVars (f : Fin 16 → A) :
    ∏ i, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 *
      (∏ j, f (wi j)) * ((∏ j, f (vi j)) * (∏ j, f (zi j))) := by
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one,mul_assoc]
  rfl

set_option maxHeartbeats 700000 in
theorem phase_monomial_eval (φ : K →+* A) (p E c r : A) (m : ℕ) (u : Index) (a : K) :
    phaseHom φ p E c r m (MvPolynomial.monomial u a) =
      (0:Series (Phases A))^(u 3) * 0^(u 4) *
      (phaseC A (liftC A (φ a * (p^(u 0)*E^(u 1)*c^(u 2)*(r^2)^(u 5))) * phaseSign A m u) *
       (X^(2*(u 0+u 1+u 2+u 5)) * waveMon r m u)) := by
  rw [phaseHom,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),splitVars]
  have hw (j : Fin 3) : phaseVars p E c r m (wi j) = waveVar r m j := by fin_cases j <;> rfl
  have hv (j : Fin 3) : phaseVars p E c r m (vi j) = plusVar A m j := by fin_cases j <;> rfl
  have hz (j : Fin 3) : phaseVars p E c r m (zi j) = minusVar A m j := by fin_cases j <;> rfl
  simp only [RingHom.comp_apply,hw,hv,hz,phase_product]
  change phaseC A (liftC A (φ a)) * (shift (liftC A p) ^ u 0 * shift (liftC A E) ^ u 1 *
    shift (liftC A c) ^ u 2 * 0 ^ u 3 * 0 ^ u 4 * shift (liftC A (r^2)) ^ u 5 *
    1 ^ u 6 * waveMon r m u * phaseC A (phaseSign A m u)) = _
  rw [shift_phaseC,shift_phaseC,shift_phaseC,shift_phaseC]
  simp only [one_pow,mul_one,map_mul,map_pow,mul_pow,pow_mul,pow_add]
  ring

theorem active_zero (A : Type*) [CommRing A] (m : ℕ) :
    active (w A) (z A) 0 m = 0 := by
  simp [active,project]

end Turns.Reversal.Straight.Infinity.Jet
