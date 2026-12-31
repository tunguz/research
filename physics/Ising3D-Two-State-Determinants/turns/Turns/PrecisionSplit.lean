import Turns.CycleBothPair
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Scalars in the squared variable and the lattice projection

The scalar expansion substitutes the square of the step variable for X.
Every term is supported at displacement zero, so multiplication realizes
the ordinary scalar action after projecting at even degree.
-/
noncomputable section
namespace Turns.CycleBoth
open PowerSeries Finset
open Walk (Laurent Site)

variable {R : Type*} [CommRing R]

def liftPower (u : R⟦X⟧) : (Laurent R)⟦X⟧ :=
  PowerSeries.map (algebraMap R (Walk.Laurent R)) (PowerSeries.expand 2 two_ne_zero u)

def liftPowerRingHom : R⟦X⟧ →+* (Laurent R)⟦X⟧ :=
  (PowerSeries.map (algebraMap R (Walk.Laurent R))).comp
    (PowerSeries.expand 2 two_ne_zero).toRingHom

@[simp] theorem liftPowerRingHom_apply (u : R⟦X⟧) :
    liftPowerRingHom u = liftPower u := rfl

@[simp] theorem liftPower_one : liftPower (1 : R⟦X⟧) = 1 := map_one liftPowerRingHom

theorem liftPower_mul (u v : R⟦X⟧) :
    liftPower (u * v) = liftPower u * liftPower v := map_mul liftPowerRingHom _ _

@[simp] theorem liftPower_X : liftPower (X : R⟦X⟧) = X ^ 2 := by
  rw [liftPower, expand_X, map_pow, map_X]

@[simp] theorem liftPower_C (a : R) :
    liftPower (C a) = C (AddMonoidAlgebra.single 0 a) := by
  rw [liftPower, expand_C, map_C]
  rfl

theorem ct_lift_mul (u : R⟦X⟧) (f : (Laurent R)⟦X⟧) :
    ct (liftPower u * f) = u * ct f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ct, coeff_mul, Walk.coeff_at_sum, coeff_mul]
  rw [← sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 % 2 = 0)]
  · refine sum_bij' (fun x _ => (x.1 / 2, x.2 / 2)) (fun x _ => (2 * x.1, 2 * x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at *
      omega
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter, Prod.mk.injEq] at *
      omega
    · rintro ⟨a,b⟩ _
      simp
    · rintro ⟨a,b⟩ hab
      simp only [mem_antidiagonal, mem_filter] at hab
      simp only [liftPower, coeff_map, coeff_ct]
      rw [show 2 * (b/2) = b by omega]
      have he := coeff_expand_mul 2 two_ne_zero u (a/2)
      rw [show 2 * (a/2) = a by omega] at he
      rw [he]
      exact AddMonoidAlgebra.coeff_single_zero_mul _ _ _
  · rintro ⟨a,b⟩ _ h
    by_contra ha
    apply h
    have hv : ¬2 ∣ a := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
    simp only [liftPower, coeff_map, coeff_expand_of_not_dvd 2 two_ne_zero u hv,
      map_zero, zero_mul]
    simp

@[simp] theorem ct_lift (u : R⟦X⟧) : ct (liftPower u) = u := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ct, liftPower, coeff_map, coeff_expand_mul]
  change (AddMonoidAlgebra.single (0 : Site) (coeff n u)).coeff 0 = _
  simp

end Turns.CycleBoth
