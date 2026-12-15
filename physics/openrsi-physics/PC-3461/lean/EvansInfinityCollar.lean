import EvansInfinityFlow
import EvansInfinityDeriv
import EvansCorrection

/- The regular singular construction on the entire normalized interval.
The leading generator is unchanged by the common diagonal scaling. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Infinity
open PC3461.Evans.Volterra
open PC3461.Evans.Horizon (mass mass_nonneg divided divided_cont divided_bound rhs
  Residual restore)

variable {f : J → ℝ} {m l : ℕ}

def collarData (n : ℕ) (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet) : Input Jet where
  n := n
  K := 1
  η := mass C
  ρ := mass R
  hK := one_pos
  hη := mass_nonneg C
  hρ := mass_nonneg R
  flow := flow
  D := divided f C
  g := divided f R
  cFlow := flow_cont
  cD := divided_cont hf hf1 C
  cg := divided_cont hf hf1 R
  bFlow := fun _ ht => flow_nonexpansive ht
  bD := divided_bound hf1 C
  bg := divided_bound hf1 R

theorem collar (n : ℕ) (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet)
    (small : mass C < (n : ℝ) + 1)
    {T : ℝ → Jet} (hT : Differentiable ℝ T)
    (hR : Residual (-M₀) Subtype.val n f C R T) :
    ∃ w : Space Jet, (∀ t, w t = (collarData n hf hf1 C R).infinity.integral w t) ∧
      ∃ Y : ℝ → Jet, Y 1 = T 1 + w ⟨1, zero_lt_one, le_rfl⟩ ∧
      Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (T 0)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - T t.val‖ ≤
        t.val^(n+1) * (mass R / (((n:ℝ)+1) - mass C))) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/t.val) • rhs (-M₀) f C t (Y t.val)) t.val) := by
  let a := collarData n hf hf1 C R
  have hsmall : mass C < ((n:ℝ) + 1) / 1 := by simpa using small
  obtain ⟨w,⟨hw,hb⟩,_⟩ := a.infinity_solution hsmall
  have he (t : J) : a.error w t.val = t.val^(n+1) • w t := a.error_eq w t
  have hde (t : J) (ht : t.val < 1) :=
    a.infinity_deriv M₀ flow_start flow_add flow_deriv hw t ht
  obtain ⟨h0,hc,he',hode⟩ := restore (b := Subtype.val) (fun t => t.property.1)
    hT hR he (by simp only [LinearMap.neg_apply, neg_neg]; exact hde)
  have hb' : ‖w‖ ≤ mass R / (((n:ℝ)+1) - mass C) := by
    simpa only [a, collarData, div_one] using hb
  refine ⟨w, hw, T + a.error w, ?_, h0, hc, fun t => (he' t).trans
    (mul_le_mul_of_nonneg_left hb' (pow_nonneg t.property.1.le _)), hode⟩
  have h1 := he ⟨1, zero_lt_one, le_rfl⟩
  simp only [one_pow, one_smul] at h1
  exact congrArg (T 1 + ·) h1

#print axioms collar
end PC3461.Evans.Infinity
