import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The first two single-axis forms in the cyclic family

For a word with one active axis, the two other axes in §5 of
`research/directional_turns/cyclic.md` supply two Laurent variables.
We take the zero-displacement coefficient in their group algebra. The
single-axis formula for the principal part is input to this calculation.
-/

noncomputable section

namespace Turns.Leading

open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

/-- The two-axis Laurent polynomial `z + z⁻¹ + w + w⁻¹ - 4`. -/
def slowPhase (R : Type*) [CommRing R] : AddMonoidAlgebra R (ℤ × ℤ) :=
  single (1, 0) 1 + single (-1, 0) 1 + single (0, 1) 1 + single (0, -1) 1 - 4

def axisPhase (α κ : R) : AddMonoidAlgebra R (ℤ × ℤ) :=
  single (0, 0) (α - 4 * κ) + single (1, 0) κ + single (-1, 0) κ +
    single (0, 1) κ + single (0, -1) κ

theorem axisPhase_eq (α κ : R) :
    axisPhase α κ = single 0 α + single 0 κ * slowPhase R := by
  simp only [axisPhase, slowPhase, ofNat_def, mul_sub, mul_add, single_mul_single,
    zero_add, mul_one, single_sub, mul_comm κ (4 : R)]
  rw [show ((0, 0) : ℤ × ℤ) = 0 by rfl]
  ring

theorem axisPhase_sq (α κ : R) :
    (axisPhase α κ ^ 2).coeff (0, 0) = (α - 4 * κ) ^ 2 + (2 * κ) ^ 2 := by
  simp only [axisPhase, sq, mul_add, add_mul, single_mul_single, coeff_add, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply]
  norm_num [Prod.mk_add_mk]
  ring

theorem axisPhase_cube (α κ : R) :
    (axisPhase α κ ^ 3).coeff (0, 0) =
        (α - 4 * κ) ^ 3 + 3 * ((α - 4 * κ) * (2 * κ) ^ 2) := by
  rw [pow_succ]
  simp only [axisPhase, sq, mul_add, add_mul, single_mul_single, coeff_add, Finsupp.add_apply,
    coeff_single, Finsupp.single_apply]
  norm_num [Prod.mk_add_mk]
  ring

/-- The prefactor is evaluated in ℕ before casting, including in characteristic
three where the denominator in the second form would vanish. -/
def singleAxisForm (k : ℕ) (α κ : R) : R :=
  ((Nat.choose (2 * k) k / (k + 1) : ℕ) : R) * (axisPhase α κ ^ (k + 1)).coeff (0, 0)

theorem singleAxis_clear (k : ℕ) (α κ : R) :
    ((k + 1 : ℕ) : R) * singleAxisForm k α κ =
      (Nat.choose (2 * k) k : R) * (axisPhase α κ ^ (k + 1)).coeff (0, 0) := by
  rw [singleAxisForm, ← mul_assoc, ← Nat.cast_mul,
    Nat.mul_div_cancel' (show k + 1 ∣ Nat.choose (2 * k) k from Nat.succ_dvd_centralBinom k)]

theorem singleAxis_first (α κ : R) :
    singleAxisForm 1 α κ = (α - 4 * κ) ^ 2 + (2 * κ) ^ 2 := by
  rw [singleAxisForm, show Nat.choose (2 * 1) 1 / (1 + 1) = 1 by decide, Nat.cast_one,
    one_mul, axisPhase_sq]

theorem singleAxis_second (α κ : R) :
    singleAxisForm 2 α κ = 2 * ((α - 4 * κ) ^ 3 + 3 * ((α - 4 * κ) * (2 * κ) ^ 2)) := by
  rw [singleAxisForm, show Nat.choose (2 * 2) 2 / (2 + 1) = 2 by decide, Nat.cast_ofNat,
    axisPhase_cube]

theorem singleAxis_mod_three (α κ : R) (h : (3 : R) = 0) :
    singleAxisForm 1 α κ = (α - κ) ^ 2 + κ ^ 2 ∧
    singleAxisForm 2 α κ = 2 * (α - κ) ^ 3 := by
  have h4 : (4 : R) = 1 := by rw [show (4 : R) = 3 + 1 by ring, h, zero_add]
  have h2 : (2 : R) = -1 := by rw [show (2 : R) = 3 - 1 by ring, h, zero_sub]
  simp [singleAxis_first, singleAxis_second, h, h4, h2]

theorem singleAxis_common_zero [IsDomain R] {α κ : R} (h : (3 : R) = 0)
    (h₁ : singleAxisForm 1 α κ = 0) (h₂ : singleAxisForm 2 α κ = 0) : α = 0 ∧ κ = 0 := by
  obtain ⟨e₁, e₂⟩ := singleAxis_mod_three α κ h
  rw [e₁] at h₁
  rw [e₂, show (2 : R) = 3 - 1 by ring, h, zero_sub] at h₂
  have he : α = κ := by simpa [sub_eq_zero] using h₂
  subst α
  simpa using h₁

end Turns.Leading
