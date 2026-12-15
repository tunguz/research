import EvansConstruct

/-! A uniform inverse bound for the tiny adjustment of the first
polynomial coefficient in the ingoing solution. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Evans.Horizon
open Irregular

theorem complementary (q : Jet) : U q =
    nil 0 q + nil 1 q + nil 2 q + nil 3 q + (1/2:ℝ) • cl (Z-P) q := by
  rw [U_eq]
  change _ = q - L (L (L (L q))) +
    L (q - L (L (L (L q)))) + L (L (q - L (L (L (L q))))) +
    L (L (L (q - L (L (L (L q)))))) +
    (1/2:ℝ) • (L (L (L (L q))) - (1/2:ℝ) • (L (L (L (L q))) + L (L (L (L (L q))))))
  simp only [map_sub, L_six]
  module

theorem inverse_bound (s : Rate) (q : Jet) : ‖invK (k s) q‖ ≤ 10^6 * ‖q‖ := by
  have he : invK (k s) q =
      (k s)⁻¹ • (conj (nil 0) q + conj (nil 1) q + conj (nil 2) q +
      conj (nil 3) q + (1/2:ℝ) • conj (cl (Z-P)) q) := by
    simp only [invK, conj, ContinuousLinearMap.comp_apply]
    change scale _ ((k s)⁻¹ • U (scale weights q)) = _
    rw [complementary]
    simp only [map_smul,map_add]
  have hx (i) := (conj (nil i)).le_opNorm q
  have hh : ‖(1/2:ℝ) • conj (cl (Z-P)) q‖ ≤ ‖conj (cl (Z-P))‖ * ‖q‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
      ((conj (cl (Z-P))).le_opNorm q)
  have hb := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (hx 0) (hx 1)) (hx 2)) (hx 3)) hh
  rw [he, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (k_pos s)).le,
    inv_mul_le_iff₀ (k_pos s)]
  apply hb.trans
  have hu := scaledEnvelope_le
  unfold scaledEnvelope at hu
  have hk := (Arb.k_bounds s).1
  have he' : ‖conj (nil 0)‖ + ‖conj (nil 1)‖ + ‖conj (nil 2)‖ + ‖conj (nil 3)‖ +
      ‖conj (cl (Z-P))‖ ≤ k s * 10^6 := by
    linarith [norm_nonneg (conj (cl P))]
  simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right he' (norm_nonneg q)

theorem projector_k (s : Rate) (x : Jet) : pr (scaledK (k s) x) = 0 := by
  simp only [scaledK, pr, conj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    scale_inv]
  change scale _ (P (K (k s) _)) = 0
  rw [P_K, map_zero]

#print axioms inverse_bound
#print axioms projector_k
end PC3461.Evans.Horizon
