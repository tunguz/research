import Magnetization.FieldEnergy

/-!
# Exponential moments of torus divergences

The shift of the bond field by a flow divided by the coupling produces
the exponential tilt of the spins by its divergence.
-/

namespace Magnetization.Fourier

open Ising3D Finset

/-- Completing the square separates the shift energy from the spin tilt. -/
private theorem flow_partition (L : ℕ) [NeZero L] (h3 : 3 ≤ L) (K h : ℝ)
    (g : InfraSite L → Fin 3 → ℝ) (t : ℝ) :
    fieldZ univ (infraEdges L) K h (fun x y => -t * infraFieldOf g x y) =
      Real.exp (-K * (infraEdges L).card - K * t ^ 2 * infraEnergy g / 2) *
        ∑ S : Finset (InfraSite L), Real.exp (K * t * (∑ x, spin S x * infraDiv g x)) *
          p2E_weight L K h S := by
  rw [fieldZ, powerset_univ, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hpair : ∑ e ∈ infraEdges L, pairSpin S e =
      ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) := by
    rw [infraEdges_sum L h3, ← univ_product_univ, sum_product]
    rfl
  rw [p2E_weight, ← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  simp only [infraTerm_eq, infraLin_smul, infraQuad_smul, sum_add_distrib,
    sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    infraLin_infraFieldOf_sum L h3, infraQuad_infraFieldOf_sum L h3, hpair]
  ring

/-- Gaussian domination controls the Gibbs exponential moment at any uniform
external field, with no sign restriction on the flow. -/
theorem flow_mgf (L : ℕ) [NeZero L] (hL : 2 ∣ L) (h3 : 3 ≤ L)
    {K : ℝ} (hK : 0 < K) (h : ℝ) (g : InfraSite L → Fin 3 → ℝ) :
    p2E_gibbs L K h (fun S => Real.exp (∑ x, spin S x * infraDiv g x)) ≤
      Real.exp (infraEnergy g / (2 * K)) := by
  have h0 := flow_partition L h3 K h g 0
  simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul, mul_zero, zero_div,
    sub_zero, Real.exp_zero, one_mul] at h0
  have he := flow_partition L h3 K h g K⁻¹
  rw [mul_inv_cancel₀ hK.ne', show K * K⁻¹ ^ 2 * infraEnergy g / 2 =
    infraEnergy g / (2 * K) by field_simp] at he
  simp only [one_mul] at he
  rw [p2E_gibbs, div_le_iff₀ (exAH_Z_pos L K h)]
  apply le_of_mul_le_mul_left _ (Real.exp_pos
    (-K * (infraEdges L).card - infraEnergy g / (2 * K)))
  rw [← he, ← mul_assoc, ← Real.exp_add, sub_add_cancel]
  change _ ≤ Real.exp _ * (∑ S, p2E_weight L K h S)
  rw [← h0]
  exact field_gaussian L hL hK.le h _

end Magnetization.Fourier
