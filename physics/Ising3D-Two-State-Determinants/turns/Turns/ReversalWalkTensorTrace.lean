import Turns.ReversalWalkDiv
import Turns.ReversalWalkTensorNorm

/-!
# The trace identity on arbitrary invariant data

Integer polynomial identities give all the ghost coefficients before any
specialization. We may therefore use formal deformations of the nine
coordinates directly, without choosing matrices over a power series ring.
-/
noncomputable section
namespace Turns.ReversalTensor
open PowerSeries Reversal Walk

variable {R : Type*} [CommRing R]

private theorem eval_ghost (p : Fin 9 → R) (n : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) p
      (LaurentNorm.ghost (series (MvPolynomial.X : Fin 9 → Poly)) n) =
      LaurentNorm.ghost (series p) n := by
  rw [LaurentNorm.map_ghost _ (constant_series _), LaurentNorm.change, map_series]
  congr 2
  funext i
  simp

private theorem ghost_integral (n : ℕ) :
    LaurentNorm.ghost (series (MvPolynomial.X : Fin 9 → Poly)) n = -6 * T (n+1) := by
  apply int_ext_of_coords
  intro A B D
  change MvPolynomial.eval₂Hom _ _ _ = MvPolynomial.eval₂Hom _ _ _
  rw [eval_ghost, ← detSeries, ghost_det, moment_eq, map_mul, map_neg, map_ofNat, neg_mul]
  rfl

theorem ghost_series (p : Fin 9 → R) (n : ℕ) :
    LaurentNorm.ghost (series p) n =
      -6 * MvPolynomial.eval₂ (Int.castRingHom R) p (T (n+1)) := by
  rw [← eval_ghost, ghost_integral, map_mul, map_neg, map_ofNat]
  rfl

theorem coeff_log_series [Algebra ℚ R] (p : Fin 9 → R) (n : ℕ) :
    (n + 1 : R) * (coeff (n+1) (logOf (series p))).coeff 0 =
      -6 * MvPolynomial.eval₂ (Int.castRingHom R) p (T (n+1)) := by
  rw [← ghost_series, LaurentNorm.ghost, LaurentNorm.logarithmic, mul_comm (invOfUnit _ _),
    ← LogDet.derivative_logOf _ (constant_series _), coeff_derivative, mul_comm _ (_ + 1)]
  have hs : (n + 1 : Laurent R) = AddMonoidAlgebra.single 0 (n+1 : R) := by
    change _ = (AddMonoidAlgebra.singleZeroRingHom : R →+* Laurent R) (n+1)
    rw [map_add, map_one, map_natCast]
  rw [hs, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

theorem eval_T_of_log_series [Algebra ℚ R] (p : Fin 9 → R) (n : ℕ) (hn : n ≠ 0) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) p (Reversal.T (2*n)) =
      algebraMap ℚ R (-(n : ℚ)/3) * (coeff (2*n) (logOf (series p))).coeff 0 := by
  have he : ∀ k : ℕ, k ≠ 0 → (k : R) * (coeff k (logOf (series p))).coeff 0 =
      -6 * MvPolynomial.eval₂Hom (Int.castRingHom R) p (T k) := by
    rintro (_|k) hk
    · contradiction
    rw [Nat.cast_succ]
    exact coeff_log_series p k
  have hc := he (2*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hc
  have hs : 6 * algebraMap ℚ R (-(n : ℚ)/3) = -(2 * (n : R)) := by
    simpa only [map_mul, map_neg, map_natCast, map_ofNat] using
      congrArg (algebraMap ℚ R) (show 6*(-(n : ℚ)/3) = -(2*(n : ℚ)) by ring)
  have hu : IsUnit (6:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (6:ℚ) ≠ 0)).map (algebraMap ℚ R)
  apply hu.mul_left_cancel
  rw [← mul_assoc (6 : R) (algebraMap ℚ R _), hs]
  linear_combination hc

end Turns.ReversalTensor

