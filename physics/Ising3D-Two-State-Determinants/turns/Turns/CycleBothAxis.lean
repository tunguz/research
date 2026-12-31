import Turns.CycleBothTracked

/-!
# Pairing opposite rays
On each axis two unit parameters allow all phase monomials of exponents
at most two in each ray. The proof tracks both the monomials and their
Euler derivatives.
-/
noncomputable section
namespace Turns.CycleBoth
open PowerSeries
open Walk (Laurent Site Ray)
open ReversalTensor (weight weight_mul straight)

variable {R : Type*} [CommRing R] {u v : R}

def slot (s : Ray) (a : R) := 1 + scalar a * chain s a

theorem slot_mul (s : Ray) (a : R) : slot s a * shift R s = chain s a := by
  rw [mul_comm]; exact (chain_eq s a).symm

theorem slot_inv (s : Ray) (a : R) : slot s a * (1 - scalar a * shift R s) = 1 := by
  rw [mul_sub, mul_one, mul_left_comm, slot_mul, slot, add_sub_cancel_right]

theorem slot_one (s : Ray) (hu : IsUnit u) : Tracked (slot s u) 1 := by
  constructor
  · rw [mul_one, slot]
    refine .add .one (.scale _ ?_)
    simpa using Generated.run s u hu Generated.one
  · rw [derivative_one, mul_zero, mul_zero]
    exact .zero

theorem slot_shift (s : Ray) (hu : IsUnit u) : Tracked (slot s u) (shift R s) := by
  have hm : Generated (slot s u * shift R s) := by
    rw [slot_mul]; simpa using Generated.run s u hu Generated.one
  exact ⟨hm, by simpa [shift, derivative.leibniz] using hm⟩

def pairSlot (i : Fin 3) (a : R) := slot (i,true) a * slot (i,false) a
def axis (i : Fin 3) (u v : R) := pairSlot i u * pairSlot i v
def z (R : Type*) [CommRing R] (i : Fin 3) : (Laurent R)⟦X⟧ := weight true i + weight false i

theorem pair_one (i : Fin 3) (hu : IsUnit u) : Tracked (pairSlot i u) 1 := by
  simpa [pairSlot] using (slot_one (i,true) hu).mul (slot_one (i,false) hu)

theorem pair_x (i : Fin 3) (hu : IsUnit u) : Tracked (pairSlot i u) (X^2) := by
  rw [← weight_mul i]
  exact (slot_shift (i,true) hu).mul (slot_shift (i,false) hu)

theorem pair_z (i : Fin 3) (hu : IsUnit u) : Tracked (pairSlot i u) (z R i) := by
  apply Tracked.add
  · simpa [pairSlot, weight, shift] using (slot_shift (i,true) hu).mul (slot_one (i,false) hu)
  · simpa [pairSlot, weight, shift] using (slot_one (i,true) hu).mul (slot_shift (i,false) hu)

theorem axis_one (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) : Tracked (axis i u v) 1 := by
  simpa [axis] using (pair_one i hu).mul (pair_one i hv)

theorem axis_x (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) : Tracked (axis i u v) (X^2) := by
  simpa [axis] using (pair_x i hu).mul (pair_one i hv)

theorem axis_z (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) : Tracked (axis i u v) (z R i) := by
  simpa [axis] using (pair_z i hu).mul (pair_one i hv)

theorem axis_xx (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) :
    Tracked (axis i u v) ((X^2)^2) := by
  rw [sq (X^2)]
  exact (pair_x i hu).mul (pair_x i hv)

theorem axis_zz (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) :
    Tracked (axis i u v) ((z R i)^2) := by
  rw [sq]
  exact (pair_z i hu).mul (pair_z i hv)

theorem axis_xz (i : Fin 3) (hu : IsUnit u) (hv : IsUnit v) :
    Tracked (axis i u v) (X^2 * z R i) := (pair_x i hu).mul (pair_z i hv)

theorem slot_straight (s : Ray) (u v : R) :
    slot s u * slot s v * straight (scalar (u+v)) (scalar (u*v)) (shift R s) = 1 := by
  rw [show straight (scalar (u+v)) (scalar (u*v)) (shift R s) =
          (1 - scalar u * shift R s) * (1 - scalar v * shift R s) by
        rw [straight, map_add, map_mul]; ring, mul_mul_mul_comm, slot_inv, slot_inv, one_mul]

theorem axis_straight (i : Fin 3) (u v : R) :
    axis i u v * (straight (scalar (u+v)) (scalar (u*v)) (weight true i) *
      straight (scalar (u+v)) (scalar (u*v)) (weight false i)) = 1 := by
  rw [axis, pairSlot, pairSlot, mul_mul_mul_comm (slot _ u), mul_mul_mul_comm]
  change slot (i,true) u * slot (i,true) v * straight _ _ (shift R (i,true)) *
    (slot (i,false) u * slot (i,false) v * straight _ _ (shift R (i,false))) = 1
  rw [slot_straight, slot_straight, one_mul]

def allAxes (u v : R) := axis 0 u v * axis 1 u v * axis 2 u v

theorem allAxes_straight (u v : R) : allAxes u v * straightSeries (u+v) (u*v) = 1 := by
  change allAxes u v * ReversalTensor.straightProduct (scalar (u+v)) (scalar (u*v))
    (weight true) (weight false) = 1
  rw [allAxes, ReversalTensor.straightProduct, Fin.prod_univ_three, mul_mul_mul_comm,
    mul_mul_mul_comm (axis 0 u v), axis_straight, axis_straight, axis_straight, one_mul, one_mul]
