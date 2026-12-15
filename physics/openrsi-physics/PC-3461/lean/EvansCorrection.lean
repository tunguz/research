import EvansHorizonKernel

/- Convert a weighted remainder estimate and the differential equation for
that remainder into a solution with the prescribed leading jet. -/
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PC3461.Evans.Horizon
open PC3461.Evans.Volterra

variable {M : Jet →ₗ[ℝ] Jet} {b : J → ℝ} {n m l : ℕ} {f : J → ℝ}

/-- The coefficient of the normalized equation after subtracting M₀ = -M
and factoring one power of the independent variable. -/
def rhs (M : Jet →ₗ[ℝ] Jet) (f : J → ℝ) (C : Fin m → Jet →L[ℝ] Jet) (t : J) (y : Jet) :=
  -(M y) + t.val • (divided f C t y)

/-- Exact residual identity for a trial T with d=n+1.
Here b(t) is the coefficient of the derivative, either v t² or t.
The power t^(d+1) is mandatory in the remainder. -/
def Residual (M : Jet →ₗ[ℝ] Jet) (b : J → ℝ) (n : ℕ) (f : J → ℝ) (C : Fin m → Jet →L[ℝ] Jet)
    (R : Fin l → Jet) (T : ℝ → Jet) : Prop :=
  ∀ t : J, t.val < 1 →
    rhs M f C t (T t.val) - (b t) • deriv T t.val =
      t.val^(n+2) • divided f R t

theorem correction_limit (n : ℕ) (w : Space Jet) (e : ℝ → Jet)
    (he : ∀ t : J, e t.val = t.val^(n+1) • w t) :
    Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hup := (ht.pow (n+1)).mul_const ‖w‖
  rw [zero_pow (Nat.succ_ne_zero n), zero_mul] at hup
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hup
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht'
  let r : J := ⟨t,ht'.1,ht'.2.le⟩
  change ‖e r.val‖ ≤ r.val^(n+1) * ‖w‖
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg ht'.1.le _)]
  exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (pow_nonneg ht'.1.le _)

/-- Restore a full solution and the pointwise error from the bounded
normalized remainder. Derivative statements are on the open collar. -/
theorem restore {C : Fin m → Jet →L[ℝ] Jet} {R : Fin l → Jet}
    {T e : ℝ → Jet} {w : Space Jet}
    (hb : ∀ t : J, 0 < b t) (hd : Differentiable ℝ T) (hr : Residual M b n f C R T)
    (he : ∀ t : J, e t.val = t.val^(n+1) • w t)
    (hde : ∀ t : J, t.val < 1 → HasDerivAt e
      ((1/(b t)) • (-M (e t.val) + t.val^(n+2) •
      (divided f C t (w t) + divided f R t))) t.val) :
    Tendsto (T+e) (𝓝[>] (0:ℝ)) (𝓝 (T 0)) ∧
    Continuous (fun t : J => (T+e) t.val) ∧
    (∀ t : J, ‖(T+e) t.val - T t.val‖ ≤ t.val^(n+1) * ‖w‖) ∧
    (∀ t : J, t.val < 1 → HasDerivAt (T+e)
      ((1/(b t)) • rhs M f C t ((T+e) t.val)) t.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hT := hd.continuous.continuousAt (x := 0)
    have h := (tendsto_nhdsWithin_of_tendsto_nhds hT).add (correction_limit n w e he)
    rw [add_zero] at h
    exact h
  · simp only [Pi.add_apply, he]
    exact (hd.continuous.comp continuous_subtype_val).add
      ((continuous_subtype_val.pow _).smul w.continuous)
  · intro t
    rw [Pi.add_apply,add_sub_cancel_left,he,norm_smul,
      Real.norm_of_nonneg (pow_nonneg t.property.1.le _)]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (pow_nonneg t.property.1.le _)
  · intro t ht
    refine ((hd t.val).hasDerivAt.add (hde t ht)).congr_deriv ?_
    have h := hr t ht
    have hpos := hb t
    apply (smul_right_injective Jet hpos.ne')
    dsimp only
    rw [smul_add, smul_smul, mul_one_div_cancel hpos.ne', one_smul,
      smul_smul, mul_one_div_cancel hpos.ne', one_smul]
    have hT : (b t) • deriv T t.val = rhs M f C t (T t.val) - t.val^(n+2) • divided f R t := by rw [← h, sub_sub_cancel]
    rw [hT, Pi.add_apply, he]
    simp only [rhs, map_add, map_smul]
    module

#print axioms correction_limit
#print axioms restore
end PC3461.Evans.Horizon
