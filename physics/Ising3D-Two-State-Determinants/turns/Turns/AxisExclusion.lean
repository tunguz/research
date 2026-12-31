import Mathlib.Basic.Complex.Basic
import Turns.AxisPressure
import Turns.AxisFourier
import Turns.PressureTransfer

/-!
# Conditional exclusions for the axis-pair models

The comparison below uses the actual logarithm of the twelve-by-twelve Fourier
determinant and the cubic pressure series. For the uniform negative sign at
order sixteen the remaining input is just one ideal membership. The longer
cutoffs also use the indicated pressure coefficients beyond sixteen.
-/

noncomputable section

namespace Turns.Axis

open PowerSeries

variable {K : Type*} [Field K] [CharZero K]
variable {b : Pattern} {s : ℚ} {N D : ℕ}

/-- Agreement at every order through the cutoff with the cubic Ising pressure. -/
def AgreesThrough (N : ℕ) (ℓ : K) (T : PowerSeries (AxisRing K)) : Prop :=
  ∀ n ≤ N, ℓ * project (coeff n (logOf T)) = (Pressure.coeff n : K)

/-- Agreement of the numerical table with the formal Ising pressure on the rows used. -/
def TableCorrect (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → Pressure.coeff n = axisPressure n

theorem table_16 : TableCorrect 16 := by
  intro n hl hu he
  obtain ⟨k, hk⟩ := he
  have : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Pressure.coeff_four
  · exact Pressure.coeff_six
  · exact Pressure.coeff_eight
  · exact Pressure.coeff_ten
  · exact Pressure.coeff_twelve
  · exact Pressure.coeff_fourteen
  · exact Pressure.coeff_sixteen

theorem table_18 (h18 : Pressure.coeff 18 = 201010408 / 3) : TableCorrect 18 := by
  intro n hl hu he
  obtain ⟨k, hk⟩ := he
  by_cases h : n = 18
  · rw [h]
    exact h18
  · exact table_16 n hl (by omega) ⟨k,hk⟩

theorem table_22 (h18 : Pressure.coeff 18 = 201010408 / 3)
    (h20 : Pressure.coeff 20 = 5162283633 / 5)
    (h22 : Pressure.coeff 22 = 16397040750) : TableCorrect 22 := by
  intro n hl hu he
  obtain ⟨k, hk⟩ := he
  have : n ≤ 18 ∨ n = 20 ∨ n = 22 := by omega
  rcases this with h | rfl | rfl
  · exact table_18 h18 n hl h ⟨k,hk⟩
  · exact h20
  · exact h22

theorem AgreesThrough.pressureMatch {ℓ : K} {T : PowerSeries (AxisRing K)}
    (hm : AgreesThrough N ℓ T) (hp : TableCorrect N) : PressureMatch T ℓ N := by
  intro n hl hu he
  rw [hm n hu, hp n hl hu he]

/-- No agreement for three arbitrary matrices with adjugates on the reverse pairs. -/
theorem no_adjugate (hs : s = 1 ∨ s = -1) (hN : 6 ≤ N)
    (hc : Certificate b s N D) (hp : TableCorrect N)
    (a : K) (A B F : Pair K) (ℓ : K) :
    ¬ AgreesThrough N ℓ (fourierAdjugate a A B F b s).det := by
  rw [det_fourierAdjugate]
  intro hm
  exact no_pressure_match hs hN hc a B.det F.det A.det (A * B * F).trace ℓ
    (hm.pressureMatch hp)

/-- No agreement for six independent scalar turns. -/
theorem no_scalar (hs : s = 1 ∨ s = -1) (hN : 6 ≤ N)
    (hc : Certificate b s N D) (hp : TableCorrect N)
    (a u v w x y z ℓ : K) :
    ¬ AgreesThrough N ℓ (fourierScalar a u v w x y z b s).det := by
  rw [det_fourierScalar]
  intro hm
  exact no_pressure_match hs hN hc a (v*y) (w*z) (u*x) (u*v*w + z*y*x) ℓ
    (hm.pressureMatch hp)

/-- Both axis families with all complex straight, turn and multiplier parameters. -/
structure Excluded (b : Pattern) (s : ℚ) (N : ℕ) : Prop where
  adjugate : ∀ (a : ℂ) (A B F : Pair ℂ) (ℓ : ℂ),
    ¬ AgreesThrough N ℓ (fourierAdjugate a A B F b s).det
  scalar : ∀ (a u v w x y z ℓ : ℂ),
    ¬ AgreesThrough N ℓ (fourierScalar a u v w x y z b s).det

theorem excluded_of_certificate (hs : s = 1 ∨ s = -1) (hN : 6 ≤ N)
    (hc : Certificate b s N D) (hp : TableCorrect N) : Excluded b s N :=
  ⟨no_adjugate hs hN hc hp, no_scalar hs hN hc hp⟩

/-- Only the degree-32 ideal certificate is needed for this cutoff. -/
theorem uniform_minus_16 (hc : Certificate .uniform (-1) 16 32) :
    Excluded .uniform (-1) 16 :=
  excluded_of_certificate (.inr rfl) (by decide) hc table_16

/-- Uniform signs, with degree 30 for +1 and degree 24 for -1. -/
theorem uniform_18 (hs : s = 1 ∨ s = -1)
    (hc : Certificate .uniform s 18 (if s = 1 then 30 else 24))
    (h18 : Pressure.coeff 18 = 201010408 / 3) :
    Excluded .uniform s 18 :=
  excluded_of_certificate hs (by decide) hc (table_18 h18)

/-- Mixed signs in the normal form `(s,-s,-s)`. -/
theorem mixed_22 (hs : s = 1 ∨ s = -1) (hc : Certificate .mixed s 22 30)
    (h18 : Pressure.coeff 18 = 201010408 / 3)
    (h20 : Pressure.coeff 20 = 5162283633 / 5)
    (h22 : Pressure.coeff 22 = 16397040750) :
    Excluded .mixed s 22 :=
  excluded_of_certificate hs (by decide) hc (table_22 h18 h20 h22)

end Turns.Axis
