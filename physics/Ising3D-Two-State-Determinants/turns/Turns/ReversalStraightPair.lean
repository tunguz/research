import Turns.ReversalStraightTaylor
import Turns.ReversalProjectionRows
import Turns.ReversalStraightFirstFaceMap

/-!
# The two active axes at the pure quadratic perturbation

These formulas hold over the polynomial coefficient domain prior to
taking any parameter moments or reducing modulo three.
-/
noncomputable section
namespace Turns.Reversal.Straight.First.Face

open PowerSeries Turns.Projection Reversal.ProjectionMoments Pole.Explicit
open Jet Jet.Face

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem two_universal [IsDomain R] (q : R) :
    Mixed.row 1 0 0 0 q 2 (2,0,0) * (1-X)^2 = -X^2 * C (q^2) := by
  apply mul_right_cancel₀ (show ((1-X)^2 : R⟦X⟧) ≠ 0 by
    intro h
    simpa using congrArg constantCoeff h)
  rw [mul_assoc,Mixed.pure,origin_two,← Mixed.slice_mul]
  have h := Mixed.square_raw (C (1:R)) (C 0) (X*C 0) (X*C 0) (X*C q)
  have hu : PowerSeries.map C (((1-X)^2 : R⟦X⟧)*(1-X)^2) =
      (r₀ (C (C 1)) (C (C 0)) X)^2 := by
    simp [r₀,pow_two,mul_assoc]
  rw [hu,h]
  refine Eq.trans ?_ (Mixed.slice_pure _ 2)
  congr 1
  simp only [map_pow,map_zero,map_one,map_X,map_C,map_neg,map_sub,map_mul]
  ring

open Taylor

theorem pick_times {A : Type*} [CommRing A] (d : Mon) (f : (Vars A)⟦X⟧) (g : A⟦X⟧) :
    pick d f * g = pick d (f * PowerSeries.map MvPolynomial.C g) := by
  ext n
  simp only [pick_coeff,coeff_mul,coeff_map,MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [mul_comm, mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul]

theorem q2_eq :
    Finsupp.equivFunOnFinite.symm q2Index = Finsupp.single 4 2 := by
  ext i
  fin_cases i <;> simp [q2Index]

theorem pick_q2 {A : Type*} [CommRing A] (u : A) :
    pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (MvPolynomial.C u) * (-X^2 * C ((MvPolynomial.X 4)^2))) = -X^2 * C u := by
  rw [q2_eq,show (C (MvPolynomial.C u) * (-X^2 * C ((MvPolynomial.X 4)^2)) :
      (Vars A)⟦X⟧) = -X^2 * C (MvPolynomial.C u * (MvPolynomial.X 4)^2) by rw [map_mul]; ring]
  ext n
  rw [pick_coeff,coeff_mul_C,coeff_mul_C,map_neg,map_neg,coeff_X_pow,coeff_X_pow]
  split <;> simp [MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial]

theorem pair_two_raw (K : Type*) [NormedField K] [CharZero K] :
    pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (select (2,0,0) * MvPolynomial.C ((6:K)⁻¹)) *
      Mixed.row 1 0 0 0 (MvPolynomial.X 4) 2 (2,0,0)) *
    (1-X)^2 = -X^2 * C ((6:K)⁻¹) := by
  rw [pick_times,map_pow,map_sub,map_one,map_X,mul_assoc,two_universal]
  simpa only [select,pow_zero,mul_one,one_mul] using pick_q2 ((6:K)⁻¹)

theorem pair_two (K : Type*) [NormedField K] [CharZero K] :
    pick (Finsupp.equivFunOnFinite.symm q2Index)
      (C (select (2,0,0) * MvPolynomial.C ((6:K)⁻¹)) * Taylor.face K (2,0,0) 2) *
    (1-X)^2 = -X^2 * C ((6:K)⁻¹) := by
  rw [pick_q]
  exact pair_two_raw K

end Turns.Reversal.Straight.First.Face
