import Turns.CycleTraceRootSwap
import Turns.CycleTraceAxisSlow

/-!
# The marked and unmarked factors after swapping powers

The denominator of each ray is removed by its defining equation. In the
slow coordinate the resulting recursion in δ has a single solution, with
coefficient in degree d equal to phase^(d+1). Differentiating the bond
variable before or after the swap yields the same coefficient.
-/

noncomputable section
namespace Turns.CycleTraceRoot

open PowerSeries CyclicAlgebra
open CycleSeries (S g lift rayRun runs phase)
open Leading.TraceWord (Phase slowV markedV)
open Walk (Site Ray Laurent)

def h : ℤ⟦X⟧ := mk fun _ => (2 : ℤ)

theorem swap_lift (a : ℤ⟦X⟧) : swap (lift _ a) = PowerSeries.map (lift ℤ) a := by
  apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro n; ext u
  rw [coeff_swap, coeff_map, lift, lift, RingHom.comp_apply, RingHom.comp_apply, coeff_C, coeff_C]
  split
  · change coeff d ((AddMonoidAlgebra.single (0 : Site) a).coeff u) =
      (AddMonoidAlgebra.single (0 : Site) (coeff d a)).coeff u
    rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp
  · simp

theorem swap_phase (r : Ray) : swap (phase (ℤ⟦X⟧) r) = C (phase ℤ r) := by
  apply PowerSeries.ext; intro d; apply PowerSeries.ext; intro n; ext u
  rw [coeff_swap, coeff_C, phase, phase, mul_comm X, coeff_C_mul, coeff_X]
  by_cases hd : d = 0 <;> by_cases hn : n = 1 <;>
    simp [hd, hn, mul_comm X, coeff_C_mul, coeff_X, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, coeff_one, apply_ite (coeff d)]

theorem swap_fast_ray (r : Ray) :
    swap (rayRun (1 : ℤ⟦X⟧) r) = C (rayRun (1 : ℤ) r) := by
  have he : ∀ (R : Type) [CommRing R],
      rayRun (1 : R) r * (1 - phase R r) = phase R r := by
    intro R _
    rw [rayRun, map_one, mul_one, mul_assoc, invOfUnit_mul _ 1 (by simp [phase]), mul_one]
  have ha := congrArg swap (he (ℤ⟦X⟧))
  have hb := congrArg (C (R := S ℤ)) (he ℤ)
  rw [map_mul, map_sub, map_one, swap_phase] at ha
  rw [map_mul, map_sub, map_one] at hb
  have hu : IsUnit (1 - C (phase ℤ r)) := by
    have hu' : IsUnit (1 - phase ℤ r) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [phase])
    simpa using hu'.map (C (R := S ℤ))
  exact hu.mul_right_cancel (ha.trans hb.symm)

theorem coeff_swap_slow_ray (r : Ray) (d : ℕ) :
    coeff d (swap (rayRun X r)) = phase ℤ r ^ (d+1) := by
  have h₁ : rayRun (X : ℤ⟦X⟧) r * (1 - phase (ℤ⟦X⟧) r * lift _ X) = phase _ r := by
    rw [rayRun, mul_assoc, invOfUnit_mul _ 1 (by simp [phase]), mul_one]
  have h₂ := congrArg swap h₁
  rw [map_mul, map_sub, map_one, map_mul, swap_phase, swap_lift, map_X, mul_sub,
    mul_one, ← mul_assoc, sub_eq_iff_eq_add] at h₂
  induction d with
  | zero =>
    rw [h₂, map_add, coeff_C, ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply (_ * X)]
    simp
  | succ d ih =>
    rw [h₂, map_add, coeff_C, ite_eq_right d.succ_ne_zero, zero_add,
      coeff_succ_mul_X, coeff_mul_C, ih, pow_succ _ (d+1)]

theorem swap_fast (j : Axis) :
    swap (g X h (.inl j)) = C (1 + runs (1:ℤ) j) := by
  simp only [g, Sum.elim_inl, runs, map_add, map_one, swap_fast_ray]

theorem swap_slow (j : Axis) :
    swap (g X h (.inr j)) = PowerSeries.map (Phase.atAxis ℤ j) slowV := by
  apply PowerSeries.ext; intro d
  simp only [g, Sum.elim_inr, runs, map_sub, map_add, swap_lift, coeff_map,
    coeff_swap_slow_ray, h, coeff_mk, map_ofNat, Phase.slowV_at]


private theorem euler_coeff {R : Type*} [CommRing R] (A : PowerSeries R) (n : ℕ) :
    coeff n (X * d⁄dX A) = n • coeff n A := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul, Nat.cast_succ, mul_comm]

theorem coeff_swap_marked (A : S (ℤ⟦X⟧)) (d : ℕ) :
    coeff d (swap (X * d⁄dX A)) = X * d⁄dX (coeff d (swap A)) := by
  apply PowerSeries.ext; intro n; ext u
  rw [coeff_swap, euler_coeff, euler_coeff, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_smul_apply, map_nsmul, coeff_swap]

theorem swap_fast_marked (j : Axis) :
    swap (X * d⁄dX (g X h (.inl j))) = C (X * d⁄dX (1 + runs (1:ℤ) j)) := by
  apply PowerSeries.ext; intro d
  rw [coeff_swap_marked, swap_fast, coeff_C, coeff_C]
  split <;> simp

private theorem phase_marked (r : Ray) (d : ℕ) :
    X * d⁄dX (phase ℤ r ^ (d+1)) = ((d+1 : ℕ) : S ℤ) * phase ℤ r ^ (d+1) := by
  have hp : X * d⁄dX (phase ℤ r) = phase ℤ r := by
    simp [phase]
  rw [derivative_pow, Nat.add_sub_cancel, mul_left_comm X, hp, mul_assoc, ← pow_succ]

theorem swap_slow_marked (j : Axis) :
    swap (X * d⁄dX (g X h (.inr j))) = PowerSeries.map (Phase.atAxis ℤ j) markedV := by
  apply PowerSeries.ext; intro d
  rw [coeff_swap_marked, swap_slow, coeff_map, coeff_map, Phase.slowV_at, Phase.markedV_at,
    map_sub, map_add, show d⁄dX (2 : S ℤ) = 0 by simpa only [map_ofNat] using derivative_C (r := (2 : Laurent ℤ)),
    sub_zero, mul_add, phase_marked, phase_marked, mul_add]

end Turns.CycleTraceRoot
