import Turns.BinaryGauge
import Turns.LiftInterpolation

/-!
# Full row rank of the scaled logarithmic Jacobian

At each point the unit Jacobian is obtained from the scaled logarithmic
Jacobian by multiplying by four and convolving each column by the unit.
The latter operation has determinant one.
-/

noncomputable section
namespace Turns.Lift

open MvPolynomial Binary.Packed Binary.Gauge

/-- The polynomial indexed by `k` represents the scaled coefficient in degree `k+1`. -/
theorem pressure_eval (x : Fin 96 → ℂ) (k : ℕ) :
    eval x (pressure ℂ k) = logAt x (k+1) := by
  have hm : Walk.mapBlocks (eval x) (Unit.blocks X) = Unit.blocks x := by
    funext u v
    ext a b
    simp only [Walk.mapBlocks, Matrix.map_apply, Unit.blocks, Walk.rule]
    split_ifs <;> simp [Matrix.one_apply]
  have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  apply mul_left_cancel₀ (show ((k+1 : ℕ) : ℂ) * 4 ≠ 0 from
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (by norm_num))
  rw [logAt_mul, pressure, map_mul, eval_C, Walk.map_moment, hm, Nat.cast_succ]
  field_simp

/-- The Jacobian of `logAt` in the even degrees `4,6,…,2n+2`. -/
def pressureJacobian (n : ℕ) (x : Fin 96 → ℂ) : Matrix (Fin n) (Fin 96) ℂ :=
  Matrix.of fun i j => eval x (pderiv j (pressure ℂ (2*i.val+3)))

theorem logPartial_eval (x : Fin 96 → ℂ) (k : ℕ) (j : Fin 96) :
    aeval x (Unit.logPartial j (k+1)) = 4 * eval x (pderiv j (pressure ℂ k)) := by
  rw [Unit.logPartial, map_neg, Walk.walks_eq, Walk.map_walks, Unit.aeval_T,
    eval_pderiv_pressure, ret, Walk.walks_eq]
  ring

theorem pressure_det {n : ℕ} (x : Fin 96 → ℂ) (e : Fin n → Fin 96) :
    (Matrix.of fun i j => aeval x (pderiv (e j) (Unit.F n i))).det =
      (4 : ℂ) ^ n * ((pressureJacobian n x).submatrix id e).det := by
  have he := Matrix.det_smul ((pressureJacobian n x).submatrix id e) (4 : ℂ)
  rw [Fintype.card_fin] at he
  rw [← he]
  refine det_convolution (unitAt x) (unitAt_zero x) _ _ fun i j => ?_
  rw [Matrix.of_apply, Unit.pderiv_F, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, logPartial_eval, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
  unfold pressureJacobian unitAt
  split <;> simp

theorem pressure_rank {n : ℕ} (x : Fin 96 → ℂ) (e : Fin n → Fin 96)
    (h : (Matrix.of fun i j => aeval x (pderiv (e j) (Unit.F n i))).det ≠ 0) :
    (pressureJacobian n x).rank = n := by
  rw [pressure_det] at h
  have hd := right_ne_zero_of_mul h
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (pressureJacobian n x)
  · simpa [Matrix.rank_of_det_ne_zero hd] using Matrix.rank_submatrix_le (pressureJacobian n x) id e

/-- The pressure interpolation point is smooth for the logarithmic coefficients. -/
theorem pressure74_smooth :
    ∃ x : Fin 96 → ℂ, (∀ s, IsAlgebraic ℚ (x s)) ∧
      (∀ s, s ∉ Set.range column74 → x s = ((seed block74 s).val : ℂ)) ∧
      (∀ n ≤ 74, PowerSeries.coeff n ((1 / 4 : ℂ) • Walk.ctLogDet (Unit.blocks x)) =
        algebraMap ℚ ℂ (Pressure.coeff n)) ∧
      (pressureJacobian 36 x).rank = 36 := by
  obtain ⟨x, halg, hfixed, hroot, hdet⟩ := pressure74
  exact ⟨x, halg, hfixed, hroot, pressure_rank x column74 hdet⟩

/-- The 73-row logarithmic Jacobian has full row rank on a nonempty principal
open set, specified by the selected integral minor. -/
theorem pressure_generic_rank148 :
    ∃ d : MvPolynomial (Fin 96) ℂ, (∃ x : Fin 96 → ℂ, eval x d ≠ 0) ∧
      ∀ x : Fin 96 → ℂ, eval x d ≠ 0 → (pressureJacobian 73 x).rank = 73 := by
  let D := minor (Unit.F 73) Binary.column148
  have hd : aeval (seed block148) D ≠ 0 := by
    unfold D
    rw [aeval_minor]
    exact (Unit.jacobianIdentity Binary.column148 block148).det148 (by simp)
  let d := MvPolynomial.map (algebraMap ℤ ℂ) D
  refine ⟨d, ?_, fun x hx => pressure_rank x Binary.column148 ?_⟩
  · by_contra! hz
    have hzero : d = 0 := MvPolynomial.funext fun x => (hz x).trans (map_zero (eval x)).symm
    have hD : D = 0 :=
      MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
        (hzero.trans (map_zero _).symm)
    exact hd (by rw [hD, map_zero])
  · rw [← aeval_minor, aeval_def, eval₂_eq_eval_map]
    exact hx

/-- Adding further even orders cannot increase the generic rank. -/
theorem pressure_rank_bound (n : ℕ) (x : Fin 96 → ℂ) :
    (pressureJacobian n x).rank ≤ 73 :=
  pressure_rank_le (fun i : Fin n => 2*i.val+3) x

end Turns.Lift
