import Turns.SpinCompute
import Turns.PressureResidues
import Turns.WalkSpinCutoff
import Turns.UnitParity

/-!
# Turning a spinor polynomial solution into an actual finite fit

Use arbitrary complex square roots of the third and fourth coordinates.
They specify the reduced transfer with straight weight a, zero reversal,
and turn parameters m,n,d. The fourth moment determines the multiplier.
-/

noncomputable section
namespace Turns.SpinCompute

def point (p : Fin 4 → ℂ) : Axis.Var → ℂ
  | .a => p 0
  | .x => p 1
  | .y => p 2
  | .z => p 3
  | .d => 0
  | .H => 1

def valP (p : Fin 4 → ℂ) (k : ℕ) : ℂ :=
  MvPolynomial.aeval (point p) (Sparse.ev (row k))

def fitEq (p : Fin 4 → ℂ) (k : ℕ) : ℂ :=
  valP p k - (Residue.pressure k : ℂ) * valP p 4

private theorem pressure_mul (k : ℕ) (hk : k ≤ 20) :
    (k : ℂ) * (Pressure.coeff k : ℂ) = 12 * (Residue.pressure k : ℂ) := by
  have h := congrArg (algebraMap ℚ ℂ) (Pressure.z_cast k)
  rw [Pressure.z_table_le_twenty k hk, map_intCast, map_div₀, map_mul,
    map_natCast, map_ofNat] at h
  rw [mul_comm (12 : ℂ)]
  exact (eq_div_iff (by norm_num : (12 : ℂ) ≠ 0)).mp h |>.symm

theorem fitEq_iff (p : Fin 4 → ℂ) (n d : ℂ) (hn : n^2 = p 2) (hd : d^2 = p 3)
    (h4 : valP p 4 ≠ 0) (k : ℕ) (hk : 4 ≤ k) (he : Even k) (hb : k ≤ 16) :
    fitEq p k = 0 ↔
    -(-(valP p 4)⁻¹) * Walk.moment (Spin.reduced (p 0) (p 1) n d) k =
      (k : ℂ) * (Pressure.coeff k : ℂ) := by
  have hs := row_correct (p 0) (p 1) n d k hk he hb
  have hp : atSpin (p 0) (p 1) n d = point p := by
    funext i
    cases i <;> simp [atSpin, point, hn, hd]
  rw [hp] at hs
  have hm := (div_eq_iff (by norm_num : (12 : ℂ) ≠ 0)).mp hs
  rw [fitEq, sub_eq_zero, neg_neg, hm, pressure_mul k (by omega), ← mul_assoc,
    mul_comm (12 : ℂ), mul_left_inj' (by norm_num : (12 : ℂ) ≠ 0),
    mul_comm ((valP p 4)⁻¹), ← div_eq_mul_inv, div_eq_iff h4]
  rfl

/-- A nondegenerate solution of the four equations at 6,8,10,12
with a nonvanishing residual at 14 gives a genuine thirteen-degree fit. -/
theorem fit_exists (p : Fin 4 → ℂ) (h : ∀ i : Fin 4, fitEq p (2*i.val+6) = 0)
    (h4 : valP p 4 ≠ 0) (h14 : fitEq p 14 ≠ 0) :
    ∃ a m n d μ : ℂ, Walk.Through 13 μ (Spin.reduced a m n d) ∧
      ¬ Walk.Through 14 μ (Spin.reduced a m n d) := by
  let n := p 2 ^ ((2 : ℂ)⁻¹)
  let d := p 3 ^ ((2 : ℂ)⁻¹)
  have hn : n ^ 2 = p 2 := Complex.cpow_ofNat_inv_pow _ 2
  have hd : d ^ 2 = p 3 := Complex.cpow_ofNat_inv_pow _ 2
  refine ⟨p 0, p 1, n, d, -(valP p 4)⁻¹, ?_, ?_⟩
  · intro k hpos hb
    by_cases ho : k % 2 = 1
    · rw [Unit.moment_odd _ k ho, show k = 2*(k/2) + 1 by omega,
        Pressure.coeff_odd, Rat.cast_zero, mul_zero, mul_zero]
    by_cases ht : k = 2
    · subst k
      rw [Spin.reduced, ← Spin.rule_eq_block, Walk.moment_two, Pressure.coeff_two]
      simp
    have he : Even k := ⟨k / 2, by omega⟩
    apply (fitEq_iff p n d hn hd h4 k (by omega) he (by omega)).mp
    by_cases hfour : k = 4
    · subst k
      simp [fitEq, Residue.pressure]
    let i : Fin 4 := ⟨(k - 6) / 2, by omega⟩
    rw [show k = 2 * i.val + 6 by dsimp [i]; omega]
    exact h i
  · intro hbad
    exact h14 ((fitEq_iff p n d hn hd h4 14 (by decide) (by decide) (by decide)).mpr
      (hbad 14 (by decide) le_rfl))

end Turns.SpinCompute
