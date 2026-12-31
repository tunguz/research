import Turns.ReversalPolesSpatialInactiveEmbed
import Turns.ReversalPolesSpatialAxis
import Turns.ReversalStraightMarkRead

/-!
# The symmetric-axis power series in the straight chart

The active exponents vanish before applying the one-variable moments.
The explicit power of τ acts on each spatial coefficient by the same
finite difference in the bond variable.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries RepeatDegree
open ProjectionMoments (Phases Exponents symPhase omegaSeries)

variable {K : Type*} [CommRing K]

def select (e : Exponents) (p : (Phases K)⟦X⟧) : K⟦X⟧ :=
  mk fun n => (coeff n p).coeff e

theorem select_coeff (e : Exponents) (p : (Phases K)⟦X⟧) (n : ℕ) :
    coeff n (select e p) = (coeff n p).coeff e := coeff_mk _ _

theorem select_sub (e : Exponents) (p q : (Phases K)⟦X⟧) :
    select e (p - q) = select e p - select e q := by
  ext1 n
  simp [select_coeff]

theorem select_Xpow (e : Exponents) (p : (Phases K)⟦X⟧) (l : ℕ) :
    select e (X^l * p) = X^l * select e p := by
  ext1 n
  rw [select_coeff,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rw [select_coeff]
  · rfl

theorem select_tau (e : Exponents) (p : (Phases K)⟦X⟧) (l : ℕ) :
    select e ((1-X^2)^l * p) = (1-X^2)^l * select e p := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, select_sub, select_Xpow, ih,
      pow_succ' _ l, mul_assoc (1-X^2), sub_mul, one_mul]

theorem project_zero (a : ℤ) :
    project 0 (symPhase K a) = PowerSeries.expand 2 (by decide) (omegaSeries K a) := Spatial.ct_phase K a

theorem project_one_ne (e : ℤ) (he : e ≠ 0) : project e (1 : AxisSeries K) = 0 := by
  ext1 n
  rw [project, coeff_mk, coeff_one, map_zero]
  split
  · rw [AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (Ne.symm he)]
  · rfl

theorem embed_Y (K : Type*) [CommRing K] (i : Fin 3) :
    embed K i Y = 1+X^2 - C (ProjectionMoments.V i + ProjectionMoments.W i)*X := by
  rw [Y_eq, Z, Axis.ray_X, Axis.ray_X,embed]
  simp only [map_sub,map_add,map_one,map_pow,map_X,map_mul,map_C]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    axisHom_one,axisHom_neg_one, ProjectionMoments.V,ProjectionMoments.W,add_mul]

end Turns.Reversal.Straight.Flux
