import Turns.CycleBothResolvent
import Turns.CycleBothNil

/-!
# Straight-factor tracking for uniform reversals

An integral bookkeeping device for the *Euler derivative*, avoiding all
division by the order. The same denominator suffices for a polynomial in
phases and its Euler derivative. After expansion to arbitrary fixed adic
precision the resulting series lie in the algebra of unit runs.
-/
noncomputable section
namespace Turns.CycleBoth
open PowerSeries
open Walk (Laurent Site Ray)

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B]

def logDer (P : (Laurent R)⟦X⟧) := X * derivative P * invOfUnit P 1

theorem map_logDer (φ : R →+* B) (P : (Laurent R)⟦X⟧) (hc : constantCoeff P = 1) :
    PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) (logDer P) =
      logDer (PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ) P) := by
  let ψ := PowerSeries.map (AddMonoidAlgebra.mapRingHom Site φ)
  have hi : ψ (invOfUnit P 1) = invOfUnit (ψ P) 1 := by
    apply left_inv_eq_right_inv (a := ψ P)
    · rw [← map_mul, mul_comm, mul_invOfUnit _ _ hc, map_one]
    · apply mul_invOfUnit
      unfold ψ
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc, map_one, Units.val_one]
  have hd : ψ (derivative P) = derivative (ψ P) := by
    apply PowerSeries.ext
    intro n
    simp only [ψ, coeff_map, coeff_derivative, map_mul, map_natCast, map_add, map_one]
  rw [logDer, map_mul, map_mul, map_X, hi, hd, logDer]

theorem Generated.mul {f g : (Laurent R)⟦X⟧} (hf : Generated f) (hg : Generated g) :
    Generated (f * g) := by
  induction hf with
  | zero => rw [zero_mul]; exact .zero
  | one => rw [one_mul]; exact hg
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact .add ih₁ ih₂
  | scale a _ ih => rw [mul_assoc]; exact .scale a ih
  | run s a ha _ ih => rw [mul_assoc]; exact .run s a ha ih

theorem Generated.neg {f : (Laurent R)⟦X⟧} (hf : Generated f) : Generated (-f) := by
  simpa using Generated.scale (-1) hf

theorem Generated.sub {f g : (Laurent R)⟦X⟧} (hf : Generated f) (hg : Generated g) :
    Generated (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Generated.pow {f : (Laurent R)⟦X⟧} (hf : Generated f) (n : ℕ) :
    Generated (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem Generated.inv_mul {f g : (Laurent R)⟦X⟧} (hf : Generated f)
    (hn : IsNilpotent (1 - f)) (hi : f * g = 1) : Generated g := by
  obtain ⟨n, hn⟩ := hn
  have hsum := geom_sum_mul (1 - f) n
  rw [hn, sub_right_comm, sub_self, zero_sub, zero_sub, mul_neg, neg_inj] at hsum
  rw [← left_inv_eq_right_inv hsum hi]
  exact Generated.sum _ _ (fun n => (Generated.one.sub hf).pow n)

def Tracked (h f : (Laurent R)⟦X⟧) : Prop :=
  Generated (h * f) ∧ Generated (h * (X * derivative f))

namespace Tracked

variable {h k f g : (Laurent R)⟦X⟧}

theorem add (hf : Tracked h f) (hg : Tracked h g) : Tracked h (f + g) := by
  unfold Tracked
  rw [map_add, mul_add, mul_add, mul_add]
  exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem sub (hf : Tracked h f) (hg : Tracked h g) : Tracked h (f - g) := by
  unfold Tracked
  rw [map_sub, mul_sub, mul_sub, mul_sub]
  exact ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem mul (hf : Tracked h f) (hg : Tracked k g) : Tracked (h*k) (f*g) := by
  constructor
  · rw [mul_mul_mul_comm]; exact hf.1.mul hg.1
  · rw [derivative.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_add]
    convert (hf.1.mul hg.2).add (hf.2.mul hg.1) using 1
    ring

theorem const (a : R) : Tracked 1 (scalar a) := by
  constructor
  · simpa using Generated.scale a Generated.one
  · rw [scalar, RingHom.comp_apply, derivative_C, mul_zero, mul_zero]
    exact .zero

theorem scale (a : R) (hf : Tracked h f) : Tracked h (scalar a * f) := by
  simpa using (const a).mul hf

theorem rightScale (a : R) (hf : Tracked h f) : Tracked h (f * scalar a) := by
  simpa using hf.mul (const a)

end Tracked
