import Turns.CycleTransformDefs

/-!
# Swapping the slow parameter and bond series

The phase coefficients have finite displacement support at each fixed
bond degree. Swapping permits the support to depend on both indices.
The map therefore needs only one direction. Its multiplication proof
exchanges two finite antidiagonal sums.
-/

noncomputable section
namespace Turns.CycleTraceRoot

open PowerSeries
open CycleSeries (S)
open Walk (Laurent Site)

variable {R : Type*} [CommRing R]

private def transpose (R : Type*) [CommRing R] : R⟦X⟧⟦X⟧ →+* R⟦X⟧⟦X⟧ where
  toFun f := mk fun d => mk fun i => coeff d (coeff i f)
  map_zero' := by
    apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro i
    simp
  map_one' := by
    apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro i
    by_cases hd : d = 0 <;> by_cases hi : i = 0 <;> simp [coeff_one, hd, hi]
  map_add' f g := by
    apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro i
    simp
  map_mul' f g := by
    apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro i
    simp only [coeff_mk, coeff_mul, map_sum]
    rw [Finset.sum_comm]

private def swapL (R : Type*) [CommRing R] :
    Laurent (R⟦X⟧) →+* PowerSeries (Laurent R) :=
  AddMonoidAlgebra.liftNCRingHom (PowerSeries.map (algebraMap R (Laurent R)))
    (C.toMonoidHom.comp (AddMonoidAlgebra.of R Site)) (fun _ _ => Commute.all _ _)

private theorem coeff_swapL (x : Laurent (R⟦X⟧)) (d : ℕ) (u : Site) :
    (coeff d (swapL R x)).coeff u = coeff d (x.coeff u) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [swapL, AddMonoidAlgebra.liftNCRingHom_single]
    change (coeff d (PowerSeries.map (algebraMap R (Laurent R)) a *
      C (AddMonoidAlgebra.single v 1))).coeff u = _
    rw [coeff_mul_C, coeff_map]
    change (AddMonoidAlgebra.single (0 : Site) (coeff d a) *
      AddMonoidAlgebra.single v 1).coeff u = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp

def swap : S (PowerSeries ℤ) →+* PowerSeries (S ℤ) :=
  (transpose (Laurent ℤ)).comp (PowerSeries.map (swapL ℤ))

theorem coeff_swap (A : S (PowerSeries ℤ)) (d n : ℕ) (u : Site) :
    (coeff n (coeff d (swap A))).coeff u = coeff d ((coeff n A).coeff u) := by
  rw [swap, RingHom.comp_apply]
  change (coeff n (coeff d (mk (fun j => mk (fun i => coeff j
    (coeff i (PowerSeries.map (swapL ℤ) A))))))).coeff u = _
  rw [coeff_mk, coeff_mk, coeff_map, coeff_swapL]

end Turns.CycleTraceRoot
