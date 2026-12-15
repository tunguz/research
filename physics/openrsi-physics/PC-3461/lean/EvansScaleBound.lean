import EvansScale
import Mathlib.Tactic.Linarith

/-! Bound the six terms in the horizon propagator in the same coordinates
as the interval calculation. The two ten-component blocks use the sup norm. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Horizon

private def B (q : Ten) : Ten :=
  fun i => (weights i)⁻¹ * A (fun j => weights j * q j) i

private def D (q : Ten) : Ten :=
  fun i => (weights i)⁻¹ * A (A (fun j => weights j * q j)) i

/-- Squaring the scaled lower-left block B erases only its first row.
The three estimates are the row sums for B², I−B², and B−B². -/
private theorem block_bounds (q : Ten) :
    ‖D q‖ ≤ 22/15 * ‖q‖ ∧ ‖q - D q‖ ≤ 17/15 * ‖q‖ ∧
    ‖B q - D q‖ ≤ 1105/1026 * ‖q‖ := by
  have h (i : Fin 10) : -‖q‖ ≤ q i ∧ q i ≤ ‖q‖ :=
    abs_le.mp (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm q i)
  have h4 := h 4
  have h7 := h 7
  have hn := norm_nonneg q
  refine ⟨?_, ?_, ?_⟩ <;> apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr <;>
    intro i <;> rw [Real.norm_eq_abs, abs_le] <;> have hi := h i <;>
    fin_cases i <;> norm_num [D, B, A, weights] at hi ⊢ <;> constructor <;> linarith

private abbrev unscale := scale (fun i => (weights i)⁻¹)

private theorem z_eq (z : Jet) :
    unscale (Z (scale weights z)) = (D z.1, D z.2) := rfl

private theorem lz_eq (z : Jet) :
    unscale (L (Z (scale weights z))) = (D z.2, D z.1) := by
  have he (q : Ten) : A (A (A q)) = A (A q) :=
    congrArg Prod.fst (L_six (q, 0))
  have e (w : Jet) : L (Z w) = (A (A w.2), A (A w.1)) :=
    Prod.ext rfl (he w.1)
  rw [e]
  rfl

private theorem p_eq (z : Jet) :
    conj (cl P) z = (1/2 : ℝ) • ((D z.1, D z.2) + (D z.2, D z.1)) := by
  change unscale ((1/2 : ℝ) • (Z (scale weights z) + L (Z (scale weights z)))) = _
  rw [map_smul, map_add, z_eq, lz_eq]

private theorem neg_eq (z : Jet) :
    conj (cl (Z-P)) z = (1/2 : ℝ) • ((D z.1, D z.2) - (D z.2, D z.1)) := by
  change unscale (Z (scale weights z) - P (scale weights z)) = _
  rw [map_sub, z_eq]
  change (D z.1, D z.2) - conj (cl P) z = _
  rw [p_eq]
  module

private theorem n0_eq (z : Jet) :
    conj (nil 0) z = (z.1 - D z.1, z.2 - D z.2) := by
  change unscale (scale weights z - Z (scale weights z)) = _
  rw [map_sub, inv_scale, z_eq]
  rfl

private theorem n1_eq (z : Jet) :
    conj (nil 1) z = (z.2 - D z.2, B z.1 - D z.1) := by
  change unscale (L (scale weights z - Z (scale weights z))) = _
  rw [map_sub, map_sub, lz_eq]
  change ((unscale (scale weights z)).2, B z.1) - (D z.2, D z.1) = _
  rw [show unscale (scale weights z) = z from inv_scale z]
  rfl

private theorem n2_eq (z : Jet) :
    conj (nil 2) z = (B z.1 - D z.1, B z.2 - D z.2) := by
  change unscale (L (L (scale weights z - Z (scale weights z)))) = _
  have he (w : Jet) : L (L (Z w)) = Z w := L_six w
  rw [map_sub, map_sub, map_sub, he, z_eq]
  rfl

private theorem n3_eq (z : Jet) :
    conj (nil 3) z = (B z.2 - D z.2, 0) := by
  change unscale (L (L (L (scale weights z - Z (scale weights z))))) = _
  have he (w : Jet) : L (L (Z w)) = Z w := L_six w
  rw [map_sub, map_sub, map_sub, map_sub, he, lz_eq]
  change (B z.2, D z.1) - (D z.2, D z.1) = _
  exact Prod.ext rfl (sub_self _)

private theorem bounds {z : Jet} {q : Ten} (h : ‖q‖ ≤ ‖z‖) :
    ‖D q‖ ≤ 22/15 * ‖z‖ ∧ ‖q - D q‖ ≤ 17/15 * ‖z‖ ∧
    ‖B q - D q‖ ≤ 1105/1026 * ‖z‖ := by
  obtain ⟨a,b,c⟩ := block_bounds q
  exact ⟨a.trans (by gcongr), b.trans (by gcongr), c.trans (by gcongr)⟩

private theorem first (z : Jet) : ‖z.1‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_left _ _

private theorem second (z : Jet) : ‖z.2‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  exact le_max_right _ _

private theorem projectors (z : Jet) :
    ‖conj (cl P) z‖ ≤ 22/15 * ‖z‖ ∧ ‖conj (cl (Z-P)) z‖ ≤ 22/15 * ‖z‖ := by
  have ha : ‖(D z.1, D z.2)‖ ≤ 22/15 * ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le (bounds (first z)).1 (bounds (second z)).1
  have hb : ‖(D z.2, D z.1)‖ ≤ 22/15 * ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le (bounds (second z)).1 (bounds (first z)).1
  rw [p_eq, neg_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  constructor
  · linarith [norm_add_le (D z.1, D z.2) (D z.2, D z.1)]
  · linarith [norm_sub_le (D z.1, D z.2) (D z.2, D z.1)]

/-- In the coframe scaling used at the inner end the propagator envelope
is at most 7.4. This bound is independent of the rate. -/
theorem scaledEnvelope_le : scaledEnvelope ≤ 37/5 := by
  have hp : ‖conj (cl P)‖ ≤ 22/15 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => (projectors z).1)
  have hm : ‖conj (cl (Z-P))‖ ≤ 22/15 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun z => (projectors z).2)
  have h0 : ‖conj (nil 0)‖ ≤ 17/15 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [n0_eq, Prod.norm_def]
    exact max_le (bounds (first z)).2.1 (bounds (second z)).2.1
  have h1 : ‖conj (nil 1)‖ ≤ 17/15 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [n1_eq, Prod.norm_def]
    refine max_le (bounds (second z)).2.1 ((bounds (first z)).2.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  have h2 : ‖conj (nil 2)‖ ≤ 1105/1026 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [n2_eq, Prod.norm_def]
    exact max_le (bounds (first z)).2.2 (bounds (second z)).2.2
  have h3 : ‖conj (nil 3)‖ ≤ 1105/1026 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [n3_eq, Prod.norm_def]
    refine max_le (bounds (second z)).2.2 ?_
    change ‖(0 : Ten)‖ ≤ _
    rw [norm_zero]
    positivity
  unfold scaledEnvelope
  linarith

#print axioms scaledEnvelope_le
end PC3461.Evans.Horizon
