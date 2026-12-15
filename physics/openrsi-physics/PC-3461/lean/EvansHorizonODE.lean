import EvansCorrection
import EvansVolterraODE
import EvansSemigroup

/- The exact solution on an irregular collar. Inputs are finite coefficient
arrays, an identity for the trial residual and a strict smallness check.
No convergence assumption on a horizon power series is made. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans.Horizon
open PC3461.Evans.Volterra

theorem collar {k v : ℝ} (hk : 0 ≤ k) (n : ℕ) (hv : 0 < v)
    {f : J → ℝ} (hf : Continuous f) (hf1 : ∀ x, 1 ≤ f x)
    {m l : ℕ} (C : Fin m → Jet →L[ℝ] Jet) (R : Fin l → Jet)
    (small : mass C < ((n : ℝ) + 1) * v / envelope)
    {T : ℝ → Jet} (hT : Differentiable ℝ T) (hR : Residual (K k) (fun t => v*t.val^2) n f C R T) :
    ∃ Y : ℝ → Jet, Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (T 0)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - T t.val‖ ≤
        t.val^(n+1) * (mass R / (((n:ℝ)+1)*v/envelope - mass C))) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/(v*t.val^2)) • rhs (K k) f C t (Y t.val)) t.val) := by
  let a := data hk n hf hf1 C R
  obtain ⟨w,⟨hw,hb⟩,_⟩ := horizon_remainder hk n hv hf hf1 C R small
  have he (t : J) : a.error w t.val = t.val^(n+1) • w t := a.error_eq w t
  have hde (t : J) (ht : t.val < 1) :=
    a.horizon_deriv hv (fun z => -K k z) (flow_start k)
      (fun s t z => (flow_add k s t z).symm) (flow_deriv k) hw t ht
  obtain ⟨h0,hc,he',hode⟩ := restore (b := fun t => v*t.val^2)
    (fun t => mul_pos hv (pow_pos t.property.1 2)) hT hR he hde
  exact ⟨T + a.error w,h0,hc,fun t => (he' t).trans
    (mul_le_mul_of_nonneg_left hb (pow_nonneg t.property.1.le _)),hode⟩

#print axioms collar
end PC3461.Evans.Horizon
