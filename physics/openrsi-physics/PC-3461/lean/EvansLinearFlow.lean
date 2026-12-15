import EvansTransferExistence
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-! A compact interval of parameters can be treated as a single
ordinary differential equation in the algebra of continuous families
of operators. In particular no numerical approximation is needed for
continuous dependence of the matching determinant. -/
open Set
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Evans.Pack

variable {P E : Type} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem linear_flow {a b : ℝ} (hab : a < b) (B : ℝ → P → E →L[ℝ] E)
    (hc : Continuous (fun p : Icc a b × P => B p.1 p.2)) :
    ∃ Φ : ℝ → C(P,E →L[ℝ] E), (∀ s v, Φ a s v = v) ∧
      ∀ x ∈ Icc a b, ∀ s v,
        HasDerivWithinAt (fun r => Φ r s v) (B x s (Φ x s v)) (Icc a b) x := by
  let A : C(Icc a b × P,E →L[ℝ] E) := ⟨_, hc⟩
  let L := b-a
  have hp : 0 < L := sub_pos.mpr hab
  let U := fun t => L • A.curry (projIcc a b hab.le (a+L*t))
  have hU : Continuous U := by
    have hc' : Continuous (fun t : ℝ => a+L*t) := by fun_prop
    exact (show Continuous (fun _ : ℝ => L) from continuous_const).smul (A.curry.continuous.comp (continuous_projIcc.comp hc'))
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := U) (s := Icc (0:ℝ) 1) hU.continuousOn
  have hn := (norm_nonneg _).trans (hK 0 (by simp))
  obtain ⟨Y,h0,hd⟩ := Transfer.linear_exists (B := U) hn hU.continuousOn hK 1
  let f := fun x => (x-a)/L
  have hm : MapsTo f (Icc a b) (Icc (0:ℝ) 1) := by
    intro x hx
    exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le, (div_le_one hp).mpr (by dsimp [L]; linarith [hx.2])⟩
  refine ⟨Y ∘ f,?_,?_⟩
  · intro s v
    rw [Function.comp_apply, show f a = 0 by simp [f], h0]
    rfl
  intro x hx s v
  have hf : HasDerivAt f (1/L) x := ((hasDerivAt_id' x).sub_const a).div_const _
  have hy := (hd _ (hm hx)).scomp (g₁ := Y) x hf.hasDerivWithinAt hm
  let F : C(P,E →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℝ E v).comp (ContinuousMap.evalCLM ℝ s)
  have hv := F.hasFDerivAt.comp_hasDerivWithinAt (f := Y ∘ f) x hy
  have h : (1/L) • (U (f x) * Y (f x)) = A.curry ⟨x,hx⟩ * Y (f x) := by
    have he : a + L * f x = x := by unfold f; field_simp; ring
    dsimp only [U]
    rw [he, projIcc_of_mem hab.le hx, smul_mul_assoc, smul_smul,
      one_div, inv_mul_cancel₀ hp.ne', one_smul]
  rw [h] at hv
  exact hv

#print axioms linear_flow
end PC3461.Evans.Pack
