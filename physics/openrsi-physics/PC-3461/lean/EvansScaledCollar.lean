import EvansScaledFlow
import EvansHorizonODE

/- Apply the irregular-end solution theorem in the actual scaled variables.
C and R are finite arrays in that basis, with the radius already absorbed. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Horizon
open PC3461.Evans.Volterra

variable {k v : ℝ} {f : J → ℝ} {m l : ℕ}

def scaledData (hk : 0 ≤ k) (n : ℕ) (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet) : Input Jet where
  n := n
  K := scaledEnvelope
  η := mass C
  ρ := mass R
  hK := scaledEnvelope_pos
  hη := mass_nonneg C
  hρ := mass_nonneg R
  flow := scaledFlow k
  D := divided f C
  g := divided f R
  cFlow := scaled_cont k
  cD := divided_cont hf hf1 C
  cg := divided_cont hf hf1 R
  bFlow := fun _ ht => scaled_bound hk ht
  bD := divided_bound hf1 C
  bg := divided_bound hf1 R

theorem scaled_collar (hk : 0 ≤ k) (n : ℕ) (hv : 0 < v)
    (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet)
    (small : mass C < ((n : ℝ) + 1) * v / scaledEnvelope)
    {T : ℝ → Jet} (hT : Differentiable ℝ T) (hR : Residual (scaledK k) (fun t => v*t.val^2) n f C R T) :
    ∃ w : Space Jet, (∀ t, w t = ((scaledData hk n hf hf1 C R).horizon hv).integral w t) ∧
      ∃ Y : ℝ → Jet, Y 1 = T 1 + w ⟨1, zero_lt_one, le_rfl⟩ ∧
      Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (T 0)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - T t.val‖ ≤
        t.val^(n+1) * (mass R / (((n:ℝ)+1)*v/scaledEnvelope - mass C))) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/(v*t.val^2)) • rhs (scaledK k) f C t (Y t.val)) t.val) := by
  let a := scaledData hk n hf hf1 C R
  obtain ⟨w,⟨hw,hb⟩,_⟩ := a.horizon_solution hv small
  have he (t : J) : a.error w t.val = t.val^(n+1) • w t := a.error_eq w t
  have hde (t : J) (ht : t.val < 1) :=
    a.horizon_deriv hv (fun z => -scaledK k z) (scaled_start k)
      (scaled_add k) (scaled_deriv k) hw t ht
  obtain ⟨h0,hc,he',hode⟩ := restore (b := fun t => v*t.val^2)
    (fun t => mul_pos hv (pow_pos t.property.1 2)) hT hR he hde
  refine ⟨w, hw, T + a.error w, ?_, h0, hc, fun t => (he' t).trans
    (mul_le_mul_of_nonneg_left hb (pow_nonneg t.property.1.le _)), hode⟩
  have h1 := he ⟨1, zero_lt_one, le_rfl⟩
  simp only [one_pow, one_smul] at h1
  exact congrArg (T 1 + ·) h1

#print axioms scaled_collar
end PC3461.Evans.Horizon
