import Turns.ReversalProjectionMomentsPole

/-!
# Finite Taylor windows on active and inactive axes

Multiplying the input by (V−c) shifts the moments by the operator
f(j+1)−c f(j). For c = 1 the coefficient of order r in Ω vanishes
after 2r+1 shifts even on negative powers. For c = 0 the ξ window
is controlled by negative degree. These are integral identities.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open Finset PowerSeries

variable {R : Type*} [CommRing R]

def shift (c : R) (f : ℤ → R) (j : ℤ) : R := f (j+1) - c * f j

theorem iter_add (c : R) (k : ℕ) (f g : ℤ → R) :
    (shift c)^[k] (f+g) = (shift c)^[k] f + (shift c)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    funext j
    simp only [shift, Pi.add_apply]
    ring

def binom (R : Type*) [CommRing R] (n : ℕ) (j : ℤ) : R := ↑(Ring.choose j n)

theorem iter_binom (k i j : ℕ) (hk : i + j < k) :
    (shift 1)^[k] (binom R i * binom R j) = 0 := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases i <;> cases j
    · have h : shift 1 (binom R 0 * binom R 0) = 0 := by
        funext n
        simp [shift, binom]
      rw [h]
      exact Function.iterate_fixed (show shift (1 : R) 0 = 0 by funext n; simp [shift]) _
    · rename_i j
      have h : shift 1 (binom R 0 * binom R (j+1)) = binom R 0 * binom R j := by
        funext n
        simp [shift, binom, Ring.choose_succ_succ]
      rw [h, ih _ _ (by omega)]
    · rename_i i
      have h : shift 1 (binom R (i+1) * binom R 0) = binom R i * binom R 0 := by
        funext n
        simp [shift, binom, Ring.choose_succ_succ]
      rw [h, ih _ _ (by omega)]
    · rename_i i j
      have h : shift 1 (binom R (i+1) * binom R (j+1)) =
          binom R i * binom R (j+1) + binom R (i+1) * binom R j + binom R i * binom R j := by
        funext n
        simp only [shift, binom, Pi.mul_apply, Pi.add_apply, Ring.choose_succ_succ, Int.cast_add]
        ring
      rw [h, iter_add, iter_add, ih i (j+1) (by omega), ih (i+1) j (by omega),
        ih i j (by omega), add_zero, add_zero]

theorem coeff_iter (k n : ℕ) (f : ℤ → R⟦X⟧) :
    coeff n ∘ (shift 1)^[k] f = (shift 1)^[k] (coeff n ∘ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext j
    simp [shift]

theorem inactive_window (k n : ℕ) (hk : 2*n < k) (j : ℤ) :
    coeff n ((shift 1)^[k] (omegaSeries R) j) = 0 := by
  have he : coeff n ∘ omegaSeries R = binom R n * binom R n := by
    funext i
    simp [omega_coeff, binom, pow_two]
  change (coeff n ∘ (shift 1)^[k] (omegaSeries R)) j = _
  rw [coeff_iter, he, iter_binom _ _ _ (by omega)]
  rfl

theorem active_window (k : ℕ) (j : ℤ) (hk : (-j).toNat ≤ k) :
    (shift 0)^[k] (xi R) j = 0 := by
  have he (f : ℤ → R⟦X⟧) (e : ℤ) : (shift 0)^[k] f e = f (e+k) := by
    clear hk
    induction k generalizing e with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', shift, ih]
      rw [zero_mul, sub_zero]
      congr 1
      omega
  rw [he, xi_eq, ite_eq_right (by omega)]

end Turns.Reversal.ProjectionMoments.Pole
