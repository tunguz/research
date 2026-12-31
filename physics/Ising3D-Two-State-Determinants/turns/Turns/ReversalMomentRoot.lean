import Turns.ReversalMomentRootAgree
import Turns.ReversalMomentAnalyticInv

/-!
# Realization of the analytic root

The denominator and all three numerators have compatible reductions.
Its inverse stays in the same congruence class as one, hence the same
strict error bound survives division and works uniformly at all orders.
-/
noncomputable section
namespace Turns.ReversalMoment.Analytic
open PowerSeries Cone.SingleFace

variable {K : Type} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem face_constants (x j q p e g b : K) (d₂ d₃ : Inact K) :
    constantCoeff (E (line x) (line j) (line q) (C d₂) (C d₃)) = 1 ∧
    constantCoeff
      (A₀ (line x) (line j) (line q) (line p) (line e) (line g) (C d₂) (C d₃)) = 0 ∧
    constantCoeff (A₁ (line x) (line j) (line q) (line b) (C d₂) (C d₃)) = 0 ∧
    constantCoeff (A₂ (line x) (line j) (line q) (C d₂) (C d₃)) = 0 := by
  simp [E,A₀,A₁,A₂,V,T,H,U,line,marker]

private theorem inverse_product {R : Type*} [CommRing R] {u f : R}
    (h : u * f = 1) (p : R) : f * (u * p) = p := by
  rw [← mul_assoc,mul_comm f u,h,one_mul]

theorem realize {x j q p e g b : K} {d₂ d₃ : Inact K}
    (hx : ‖x‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1)
    (hp : ‖p‖ ≤ 1) (he : ‖e‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd₂ : Bounded (C d₂) 1) (hd₃ : Bounded (C d₃) 1) :
    ∃ (μ : ℝ) (a : Root (D K)), 0 ≤ μ ∧ μ < 1 ∧ Realized x j q p e g b d₂ d₃ μ a := by
  let μ := max ‖x‖ (max ‖j‖ ‖q‖)
  have hx' : ‖x‖ ≤ μ := le_max_left _ _
  have hj' : ‖j‖ ≤ μ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hq' : ‖q‖ ≤ μ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hμ := (norm_nonneg x).trans hx'
  have hμ' : μ < 1 := max_lt hx (max_lt hj hq)
  obtain ⟨hQ,h₀,h₁,h₂⟩ := face_constants x j q p e g b d₂ d₃
  obtain ⟨hE,hA₀,hA₁,hA₂⟩ :=
    agree_face hx' hj' hq' hμ'.le hp he hg hb hd₂ hd₃
  obtain ⟨v,hv,hvb,hvd⟩ := inverse_close hE.decays hQ hE.diff hμ'
  have hv' : Agree μ (v : (Inact K)⟦X⟧) 1 := ⟨v.property,hvb,bounded_one,hvd⟩
  have h₀' := hv'.mul hA₀
  have h₁' := hv'.mul hA₁
  have h₂' := hv'.mul hA₂
  rw [one_mul] at h₀' h₁' h₂'
  let a : Root (D K) :=
    ⟨⟨_,h₀'.decays⟩,⟨_,h₁'.decays⟩,⟨_,h₂'.decays⟩⟩
  refine ⟨μ,a,hμ,hμ',hQ,h₀,h₁,h₂,?_,?_,?_,h₀'.left,?_,?_,h₀'.diff,h₀'.improve hd₂ hd₃⟩
  · exact inverse_product hv
      (-A₀ (line x) (line j) (line q) (line p) (line e) (line g) (C d₂) (C d₃))
  · exact inverse_product hv (-A₁ (line x) (line j) (line q) (line b) (C d₂) (C d₃))
  · exact inverse_product hv (-A₂ (line x) (line j) (line q) (C d₂) (C d₃))
  · simpa only [sub_zero] using h₁'.diff
  · simpa only [sub_zero] using h₂'.diff

end Turns.ReversalMoment.Analytic
