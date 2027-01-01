import PerDoubleGeom
import PerLift

/-! # Pressure decreases under simultaneous doubling of all three periods -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

private theorem bondZ_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (f : V → Fin 3 → V) (h : ℝ) : 0 ≤ bondZ f h :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem Z_double_le (n : ℕ) [NeZero n] (h : ℝ) : Z (2*n) h ≤ Z n h ^ 8 := by
  let f := forward n
  let g := liftShift f (seamA n)
  let k := liftShift g (seamB n)
  have A : bondZ g h ≤ bondZ f h ^ 2 := lift_le f (seamA n) h
  have B : bondZ k h ≤ bondZ g h ^ 2 := lift_le g (seamB n) h
  have C : bondZ (eightShift n) h ≤ bondZ k h ^ 2 := lift_le k (seamC n) h
  rw [Z_eq_bondZ, Z_eq_bondZ, ← bondZ_congr _ _ _ (reassemble_step n)]
  calc
    _ ≤ bondZ k h ^ 2 := C
    _ ≤ (bondZ g h ^ 2) ^ 2 := pow_le_pow_left₀ (bondZ_nonneg k h) B _
    _ ≤ ((bondZ f h ^ 2) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (bondZ_nonneg g h) A _) _
    _ = _ := by simp only [← pow_mul, f]

theorem pressure_double_le (n : ℕ) [NeZero n] (h : ℝ) :
    pressure h (2*n) ≤ pressure h n := by
  have Zpos : 0 < Z (2*n) h := DSS.part_pos _ _
  have hl : lp (2*n) h ≤ 8 * lp n h := by
    have hlog := Real.log_le_log Zpos (Z_double_le n h)
    rw [Real.log_pow] at hlog
    norm_num at hlog
    exact hlog
  simp only [pressure, NeZero.ne, ↓reduceDIte, pres, Nat.cast_mul, Nat.cast_ofNat]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (8 * lp n h) * (n : ℝ)^3 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

end Ising3D.Per
