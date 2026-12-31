import Magnetization.CertificateOuter
import Magnetization.CertificateOuterDeletion
import Magnetization.CertificateGasModel
import Magnetization.CertificateQpoly

/-!
# Outer-circle nonvanishing for the polynomial in the cubic Ising model

The identity between the site gas and `IsingGalois.Qpoly` lets the
vertex-deletion argument apply to the same polynomials as the field
expansion. The result holds for any finite graph of maximum degree six.
-/

noncomputable section
namespace Magnetization.Certificate.Outer

open Real Finset
open scoped ComplexConjugate

lemma outer_interaction {w : ℂ} (hw : ‖w‖ = 1) :
    ‖1 - 1 / w^2‖ = 2 * |w.im| := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hid : (1 - 1 / w^2) * w = 2 * (w.im : ℂ) * Complex.I := by
    calc
      _ = w - w⁻¹ := by field_simp
      _ = w - conj w := by rw [Complex.inv_eq_conj hw]
      _ = _ := by apply Complex.ext <;> simp; ring
  calc
    _ = ‖(1 - 1 / w^2) * w‖ := by rw [norm_mul, hw, mul_one]
    _ = _ := by rw [hid, norm_mul, norm_mul]; simp

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At s = 0 the interaction is trivial, so occupied sites are independent. -/
private lemma independent (S : Finset V) (a : V → ℂ) (h : ∀ i, ‖a i‖ < 1) :
    Z G 1 S a ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hu : update 1 (nbr G S i) a = a := by funext; simp [update]
    have hn : 1 + a i ≠ 0 := by
      intro h₀
      have he : a i = -1 := by linear_combination h₀
      have := h i
      rw [he, norm_neg, norm_one] at this
      exact lt_irrefl _ this
    rw [Z_insert G 1 S i a hi, hu, ← one_add_mul]
    exact mul_ne_zero hn ih

/-- Nonvanishing up to the exponential threshold on the unit circle. -/
theorem outer_zero_free [Fintype V] (hdeg : ∀ i, (nbr G univ i).card ≤ 6)
    {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ < exp (-L |w.im|)) :
    (specialized G (w^2)).eval z ≠ 0 := by
  have hw2 : ‖w^2‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hn : w^2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hw2]; norm_num)
  change Qeval G z (w^2) ≠ 0
  rw [← Z_eq_Qeval G z (w^2) hn hdeg]
  have ha : ‖z * (w^2)^3‖ = ‖z‖ := by rw [norm_mul, norm_pow, hw2, one_pow, mul_one]
  have hd := outer_interaction hw
  rcases (abs_nonneg w.im).eq_or_lt with hs | hs
  · rw [← hs, mul_zero, norm_eq_zero, sub_eq_zero] at hd
    rw [← hs, show L 0 = 0 by simp [L], neg_zero, exp_zero] at hz
    rw [← hd]
    exact independent G _ _ (fun _ ↦ ha.trans_lt hz)
  · have hW : ‖1 / w^2‖ = 1 := by rw [norm_div, norm_one, hw2, div_one]
    exact (gas_zero_free G hs hW hd univ (fun i _ ↦ hdeg i) _
      (fun _ ↦ ha.le.trans hz.le)).1

end Magnetization.Certificate.Outer
