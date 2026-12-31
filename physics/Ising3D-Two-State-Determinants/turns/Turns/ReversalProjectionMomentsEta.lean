import Turns.ReversalProjectionMomentsFilteredLog

/-! # The independent p,E,q filtration survives the Laurent shift -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries RepeatDegree Filtration

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem piece_mem (u : Filtration R) (M B ρ ℓ p E q : R)
    (hp : p ∈ u.F 1) (he : E ∈ u.F 1) (hq : q ∈ u.F 1)
    (m r n j y : ℕ) (hm : m ≤ 3) :
    coeff y (piece M B ρ ℓ p E q m r n j) ∈ u.F m := by
  let A := family M B ρ ℓ p E q
  have h := u.ps.ps.log_mem A
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem hp)))
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem he)))
    (u.ps.ps.C_mem (u.ps.C_mem (u.C_mem hq)))
  rw [piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose]
  have hh := u.ps.ps.active_mem (h y n) (omegaSeries R⟦X⟧) (xi R⟦X⟧)
    (fun e he => by simp [xi_eq, not_lt_of_ge he]) m hm
  exact u.coeff_mem (u.ps.coeff_mem hh r) j

theorem nonnegative_mem (u : Filtration R) (M B ρ ℓ p E q : R)
    (hp : p ∈ u.F 1) (he : E ∈ u.F 1) (hq : q ∈ u.F 1)
    (N m n : ℕ) (hm : m ≤ 3) :
    coeff n (nonnegative M B ρ ℓ p E q N m) ∈ u.F m := by
  rw [coeff_nonnegative]
  exact (u.F m).sum_mem fun i _ => Ideal.mul_mem_left _ _
    (piece_mem u M B ρ ℓ p E q hp he hq m _ _ _ _ hm)

theorem eta_order (M B ρ ℓ p E q : R) (N m n d : ℕ) (hm : m ≤ 3) (hd : d < m) :
    coeff d (coeff n (nonnegative (C M) (C B) (C ρ) (C ℓ)
      (X*C p) (X*C E) (X*C q) N m)) = 0 := by
  have hx (a : R) : X*C a ∈ (variableOrder R).F 1 :=
    Ideal.mem_span_singleton.mpr (by rw [pow_one]; exact dvd_mul_right _ _)
  have h := nonnegative_mem (variableOrder R) (C M) (C B) (C ρ) (C ℓ)
    (X*C p) (X*C E) (X*C q) (hx p) (hx E) (hx q) N m n hm
  exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp h) d hd

end Turns.Reversal.ProjectionMoments.Pole.Explicit
