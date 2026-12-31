import Turns.ReversalProjectionMomentsDifference

/-!
# A uniform phase window for the three-variable projection

A sufficiently high product of any of the three local parameters
Vᵢ−vᵢ annihilates the desired projected coefficient. The bound depends
only on the a₀ precision and total negative degree, never on Y-degree.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole
open Finset PowerSeries

variable {R : Type*} [CommRing R]

def T (f g h : ℤ → R) : Phases R →+ R where
  toFun P := project P f g h
  map_zero' := by simp [project]
  map_add' P Q := by
    unfold project
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem T_single (f g h : ℤ → R) (e : Exponents) (r : R) :
    T f g h (AddMonoidAlgebra.single e r) = r * f e.1 * g e.2.1 * h e.2.2 := by
  change project _ _ _ _ = _
  rw [project, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

def step (i : Fin 3) (c : R) : Phases R := V i - const c

theorem T_step (P : Phases R) (f g h : ℤ → R) (i : Fin 3) (c : R) :
    T f g h (P * step i c) =
      T (if i = 0 then shift c f else f) (if i = 1 then shift c g else g)
        (if i = 2 then shift c h else h) P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, map_add]
  | single e r =>
    rw [step, mul_sub, map_sub, V, const, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, T_single, T_single, T_single]
    fin_cases i <;> simp [shift, axis] <;> ring

theorem T_pow (P : Phases R) (f g h : ℤ → R) (i : Fin 3) (c : R) (k : ℕ) :
    T f g h (P * step i c ^ k) =
      T (if i = 0 then (shift c)^[k] f else f) (if i = 1 then (shift c)^[k] g else g)
        (if i = 2 then (shift c)^[k] h else h) P := by
  induction k generalizing f g h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, T_step, ih]
    fin_cases i <;> simp [Function.iterate_succ_apply]

def channel (R : Type*) [CommRing R] (m : ℕ) (i : Fin 3) : ℤ → R⟦X⟧ :=
  if i.val < m then xi R else omegaSeries R

theorem channel_window (m : ℕ) (i : Fin 3) (k r n : ℕ) (hk : max (2*r) n < k)
    (j : ℤ) (hj : (-j).toNat ≤ n) :
    (X : R⟦X⟧)^(r+1) ∣ (shift (point R⟦X⟧ m i))^[k] (channel R m i) j := by
  unfold point channel
  split
  · rw [active_window _ _ (by omega)]
    exact dvd_zero _
  · exact X_pow_dvd_iff.mpr fun l hl => inactive_window _ _ (by omega) _

theorem partial_window (m : ℕ) (i : Fin 3) (k r n : ℕ) (hk : max (2*r) n < k)
    (P : Phases R⟦X⟧) (hP : Bounded P n) :
    (X : R⟦X⟧)^(r+1) ∣ active (omegaSeries R) (xi R) (P * step i (point R⟦X⟧ m i)^k) m := by
  change _ ∣ T (channel R m 0) (channel R m 1) (channel R m 2) _
  rw [T_pow]
  change _ ∣ project _ _ _ _
  unfold project Finsupp.sum
  apply Finset.dvd_sum
  intro e he
  have h := hP e he
  unfold cost at h
  fin_cases i
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact channel_window m 0 k r n hk _ (by omega)
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact channel_window m 1 k r n hk _ (by omega)
  · apply dvd_mul_of_dvd_right
    exact channel_window m 2 k r n hk _ (by omega)

end Turns.Reversal.ProjectionMoments.Pole
