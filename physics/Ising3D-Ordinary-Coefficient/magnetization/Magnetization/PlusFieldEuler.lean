import Magnetization.CertificateSeries

/-! # Minus sets and the finite plus-boundary activity polynomial

The exponent of the temperature variable counts half the full edge
boundary, including edges leaving the volume. Euler differentiation in
the activity weights each configuration by its number of minus spins.
-/

namespace Magnetization

open Ising3D Certificate Polynomial

private theorem plus_activity_monomials (A : Finset Site) (Y : ℂ) :
    activity A Y = ∑ S ∈ A.powerset, monomial S.card (Y ^ isoFld_half S) := by
  rw [activity, Inner.boxQ, exAH_QV, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, coe_eval₂RingHom, eval₂_pow, eval₂_X,
    ← Inner.bonds_add_half, Nat.add_sub_cancel_left]

/-- Sum of the relative Boltzmann weights over all minus sets. -/
theorem plus_activity_eval (A : Finset Site) (Y z : ℂ) :
    (activity A Y).eval z = ∑ S ∈ A.powerset, z ^ S.card * Y ^ isoFld_half S := by
  rw [plus_activity_monomials, eval_finsetSum]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [eval_monomial, mul_comm]

/-- The Euler derivative counts each possible marked minus spin once. -/
theorem plus_activity_derivative (A : Finset Site) (Y z : ℂ) :
    z * (derivative (activity A Y)).eval z =
      ∑ S ∈ A.powerset, (S.card : ℂ) * (z ^ S.card * Y ^ isoFld_half S) := by
  rw [plus_activity_monomials, _root_.map_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [derivative_monomial, eval_monomial]
  cases S.card with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

end Magnetization
