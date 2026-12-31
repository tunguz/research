import Turns.SeedSeries
import Mathlib.Data.Rat.Defs

/-! # Pressure input to the binary interpolation witness

The rational pressure coefficients are inputs from
`research/directional_turns/witness74.py`. The integer logarithmic derivative
and the unit obtained by exponentiating this jet are verified here.
-/

namespace Turns.Seed

/-- Coefficients of the pressure jet through degree 18, extended by zero. -/
def pressure : ℕ → ℚ
  | 4 => 3
  | 6 => 22
  | 8 => 375 / 2
  | 10 => 1980
  | 12 => 24044
  | 14 => 319170
  | 16 => 18059031 / 4
  | 18 => 201010408 / 3
  | _ => 0

/-- Coefficients of the Euler derivative of the pressure. -/
def pressureD : ℕ → ℤ
  | 4 => 12
  | 6 => 132
  | 8 => 1500
  | 10 => 19800
  | 12 => 288528
  | 14 => 4468380
  | 16 => 72236124
  | 18 => 1206062448
  | _ => 0

theorem pressureD_eq (n : ℕ) (hn : n ≤ 18) :
    (pressureD n : ℚ) = n * pressure n := by
  have h : ∀ i : Fin 19, (pressureD i.val : ℚ) = i.val * pressure i.val := by
    decide +kernel
  exact h ⟨n, Nat.lt_succ_of_le hn⟩

/-- The exponential of the pressure jet, truncated in degree 18. -/
def pressureUnit : ℕ → ℤ
  | 0 => 1
  | 4 => 3
  | 6 => 22
  | 8 => 192
  | 10 => 2046
  | 12 => 24853
  | 14 => 329334
  | 16 => 4649601
  | 18 => 68884356
  | _ => 0

theorem pressure_exp : ExpJet pressureD pressureUnit 18 := by
  have h : ∀ i : Fin 19, (i.val : ℤ) * pressureUnit i.val =
      conv pressureD pressureUnit i.val := by
    decide +kernel
  exact ⟨rfl, fun n hn => h ⟨n, Nat.lt_succ_of_le hn⟩⟩

end Turns.Seed
