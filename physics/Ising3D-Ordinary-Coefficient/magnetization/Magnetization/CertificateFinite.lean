import Magnetization.CertificateStrip
import Magnetization.CertificateVolume
import Magnetization.DiskGrowth

/-!
# Complex growth for a finite volume

The graph need not be regular. Missing bonds are represented by the plus
boundary convention in the LLQS polynomial. The hypotheses on the inner
disk are placed on subvolumes and do not hold for a periodic lattice.
-/

noncomputable section
namespace Magnetization.Certificate

open Polynomial IsingGalois Real Outer

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Normalization of uⱼ on a finite graph with plus exterior. -/
def freq (j : ℕ) : ℂ[X] :=
  (Fintype.card α : ℂ)⁻¹ • (logDerivCoeff (Qpoly G) j).map (Int.castRingHom ℂ)

lemma freq_eval (j : ℕ) (Y : ℂ) :
    (freq G j).eval Y = (Fintype.card α : ℂ)⁻¹ * logDerivCoeff (specialized G Y) j := by
  rw [freq, eval_smul, smul_eq_mul, eval_map, specialized_logDerivCoeff, coe_eval₂RingHom]

variable [Nonempty α]

theorem freq_le_iff (j : ℕ) (Y : ℂ) (C : ℝ) :
    ‖(freq G j).eval Y‖ ≤ C ↔
      ‖logDerivCoeff (specialized G Y) j‖ ≤ (Fintype.card α : ℝ) * C := by
  rw [freq_eval, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]

lemma freq_outer (hdeg : ∀ i, (nbr G Finset.univ i).card ≤ 6)
    {j : ℕ} (hj : 0 < j) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(freq G j).eval (w^2)‖ ≤ exp (j * L |w.im|) :=
  (freq_le_iff G _ _ _).mpr (logDeriv_outer G hdeg hj hw)

lemma freq_inner {Y : ℂ}
    (hi : ∀ z : ℂ, ‖z‖ < exp (-Inner.F) → Qeval G z Y ≠ 0) {j : ℕ} (hj : 0 < j) :
    ‖(freq G j).eval Y‖ ≤ exp (j * Inner.F) := by
  refine (freq_le_iff G _ _ _).mpr ?_
  refine (logDerivCoeff_bound _ (specialized_coeff_zero G Y) Inner.F hi hj).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (specialized_natDegree_le G Y)) (exp_pos _).le

/-- The full conclusion comprises both frequency bounds and the zero-free
activity disk at a complex temperature. -/
def ComplexEstimate (Y : ℂ) : Prop :=
  (∀ j : ℕ, 0 < j → ‖(freq G j).eval Y‖ ≤ exp (0.99 * j * diskGrowth Y)) ∧
  ∀ z : ℂ, ‖z‖ < exp (-(0.99 * diskGrowth Y)) → Qeval G z Y ≠ 0

theorem finite_of_inner
    (hdeg : ∀ i, (nbr G Finset.univ i).card ≤ 6)
    (hd : ∀ j : ℕ, 0 < j → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖logDerivCoeff (specialized G (y : ℂ)) j‖ ≤ (Fintype.card α : ℝ))
    (hi : ∀ Y : ℂ, ‖Y‖ ≤ Inner.R → ∀ z : ℂ, ‖z‖ < exp (-Inner.F) → Qeval G z Y ≠ 0)
    {Y : ℂ} (hY : ‖Y‖ < 1) : ComplexEstimate G Y := by
  have hb (j : ℕ) (hj : 0 < j) :
      ‖(freq G j).eval Y‖ ≤ exp (0.99 * j * diskGrowth Y) := by
    refine disk_growth (Nat.cast_pos.mpr hj) ⟨?_, ?_, ?_⟩ hY
    · intro y hy
      rw [freq_le_iff, mul_one]
      exact hd j hj _ hy
    · intro W hW
      exact freq_inner G (hi W hW) hj
    · intro w hw
      exact freq_outer G hdeg hj hw
  refine ⟨hb, zero_free_of_logDerivCoeff_bound _ (specialized_coeff_zero G Y)
    _ (Fintype.card α) ?_⟩
  intro j hj
  have he := (freq_le_iff G _ _ _).mp (hb j hj)
  rwa [show (j : ℝ) * (0.99 * diskGrowth Y) = 0.99 * j * diskGrowth Y by ring]

end Magnetization.Certificate
