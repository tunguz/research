import Magnetization.Model
import Magnetization.Groups

open Polynomial IsingGalois
noncomputable section
namespace Magnetization

def amplitude (j : ℕ) : ℝ[X] := (2:ℝ) • (G j).map (algebraMap ℚ ℝ)

def ComplexTemperature : Prop := ∀ j : ℕ, 0 < j → ∀ Y : ℂ, ‖Y‖ < 1 →
  ‖aeval Y (amplitude j)‖ ≤ 2 * Real.exp (0.99 * j * diskGrowth Y)

theorem activity_expansion (n : ℕ) (hQ : Cpoly n = (1-X)^n * Bpoly n) :
    row n = 1 + ∑ j ∈ Finset.Icc 1 n,
      (((2*n).choose (n+j) : ℝ) / (2*n).choose n) • amplitude j := by
  let f := algebraMap ℚ ℝ
  have hm : row n = (central n)⁻¹ • (Cpoly n).map f := by
    rw [row, hQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, map_X, mul_smul_comm]
  rw [hm, Cpoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum,
    smul_add, Finset.smul_sum]
  have hc : 0 < ((2*n).choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  congr 1
  · rw [smul_eq_C_mul, ← C_mul, show f _ = central n from by simp [f, central],
      inv_mul_cancel₀ (central_pos n).ne', C_1]
  · apply Finset.sum_congr rfl
    intro j _
    rw [smul_eq_C_mul (p := G j), Polynomial.map_mul, Polynomial.map_C,
      _root_.map_natCast, ← smul_eq_C_mul, smul_smul, amplitude, smul_smul]
    unfold central f
    congr 1
    ring

end Magnetization
