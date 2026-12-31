import Turns.ReversalMomentRows
import Turns.ReversalRepeatDegreeTranspose
import Turns.ReversalWalkTensorMap

/-!
# Separating the marker and bond variables in the last pole

The phase coefficients are Laurent polynomials on the three cubic axes.
The map below moves the marker outside the phase ring, where it can be
transposed with the bond variable. At fixed bidegree its effect on every
phase coefficient is exact.
-/

noncomputable section
namespace Turns.ReversalMoment
open PowerSeries Walk ReversalTensor
open Reversal.Poles (integers)
open RepeatDegree (transpose transpose_C transpose_involution coeff_transpose)

variable {R : Type*} [CommRing R]

def phaseMap (R : Type*) [CommRing R] :
    Laurent (R⟦X⟧) →+* PowerSeries (Laurent R) :=
  AddMonoidAlgebra.liftNCRingHom (PowerSeries.map (algebraMap R (Laurent R)))
    (C.toMonoidHom.comp (AddMonoidAlgebra.of R Site)) (fun _ _ => Commute.all _ _)

theorem coeff_phaseMap (x : Laurent (R⟦X⟧)) (d : ℕ) (u : Site) :
    (coeff d (phaseMap R x)).coeff u = coeff d (x.coeff u) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [phaseMap, AddMonoidAlgebra.liftNCRingHom_single]
    change (coeff d (PowerSeries.map (algebraMap R (Laurent R)) a *
      C (AddMonoidAlgebra.single v 1))).coeff u = _
    rw [coeff_mul_C, coeff_map]
    change (AddMonoidAlgebra.single (0 : Site) (coeff d a) *
      AddMonoidAlgebra.single v 1).coeff u = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp


theorem phaseMap_scalar (a : R⟦X⟧) :
    phaseMap R (AddMonoidAlgebra.single 0 a) =
      PowerSeries.map (algebraMap R (Laurent R)) a := by
  rw [phaseMap, AddMonoidAlgebra.liftNCRingHom_single]
  change _ * C (AddMonoidAlgebra.single (0 : Site) (1 : R)) = _
  change _ * C (1 : Laurent R) = _
  rw [map_one, mul_one]

theorem phaseMap_axis (d : Site) :
    phaseMap R (AddMonoidAlgebra.single d 1) =
      C (AddMonoidAlgebra.single d 1) := by
  rw [phaseMap, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem phaseMap_weight (b : Bool) (i : Fin 3) :
    PowerSeries.map (phaseMap R) (weight b i) =
      PowerSeries.map C (weight b i) := by
  rw [weight, weight, map_mul, map_mul, map_X, map_X, map_C, map_C, phaseMap_axis]

theorem transpose_map_C (a : R⟦X⟧) :
    transpose R (PowerSeries.map C a) = C a := by
  rw [← transpose_C, transpose_involution]

theorem transpose_phase (v : Fin 8 → R⟦X⟧) :
    transpose (Laurent R) (PowerSeries.map (phaseMap R) (series (restore v))) =
      invariantTensor (restore (fun i => PowerSeries.map scalar (v i))) (C (X^2))
        (fun j => C (weight true j + weight false j)) := by
  rw [series, map_invariant, map_invariant, map_restore, map_restore, map_restore]
  congr 1
  · congr 1
    funext i
    simp only [Function.comp_apply, scalar, RingHom.comp_apply, map_C]
    change transpose (Laurent R) (C (phaseMap R (AddMonoidAlgebra.single 0 (v i)))) = _
    rw [phaseMap_scalar, transpose_C]
    ext1 m
    rw [coeff_map, coeff_map, coeff_map]
    rfl
  · rw [map_pow, map_X, ← map_X (C (R:=Laurent R)), ← map_pow (PowerSeries.map _), transpose_map_C]
  · funext j
    simp only [Function.comp_apply, Pi.add_apply, map_add, phaseMap_weight, transpose_map_C]

namespace Marker

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {Y : Reversal.Poles.Pt K}

def mark (M : Marker Y) (i : Fin 8) : K⟦X⟧ := ((M.y i).map (integers K).subtype : Polynomial K)

/-- The outer variable counts bonds and the inner variable counts marker degree. -/
def axisSeries (M : Marker Y) : (Laurent K)⟦X⟧⟦X⟧ :=
  PowerSeries.map (phaseMap K) (series (restore M.mark))

theorem constant_axis (M : Marker Y) : constantCoeff M.axisSeries = 1 := by
  rw [axisSeries, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constant_series, map_one]

theorem transpose_axis (M : Marker Y) :
    transpose (Laurent K) M.axisSeries =
      invariantTensor (restore (fun i => PowerSeries.map scalar (M.mark i))) (C (X^2))
        (fun j => C (weight true j + weight false j)) :=
  transpose_phase M.mark

end Marker
end Turns.ReversalMoment
