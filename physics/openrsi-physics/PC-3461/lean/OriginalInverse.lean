import OriginalComposition

/- A homeomorphism carrying the metric in every chart also carries the inverse metric comparison in all charts of the opposite direction. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace PC3461.Original
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit Global AdSGeometry
local notation "Jac" => AdSGeometry.D
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ : ℝ} {F : H → ℝ}

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {𝒜 : Set (Patch X)} {ℬ : Set (Patch Y)} {𝒞 : Set (Patch Z)}
    {P : Patch X} {Q : Patch Y} {R : Patch Z} {x y : E} {f g : E → E}
    {φ : X ≃ₜ Y} {ψ : Y ≃ₜ Z} {c t : ℝ}

def Nonsingular (𝒜 : Set (Patch X)) := ∀ P ∈ 𝒜, ∀ x ∈ P.dom,
  ∀ f : E →L[ℝ] E, ∀ b : E → ℝ, ∀ c : ℝ, c ≠ 0 → (∀ u, b (f u) = c * P.sq x u) →
    Function.Bijective f

theorem Carries.symm (h : Carries 𝒜 ℬ φ c) (b : Nonsingular 𝒜) (hc : c≠0) :
    Carries ℬ 𝒜 φ.symm c⁻¹ := by
  intro Q hq P hp x hx g cg hg l
  have t : Q.proj x = φ (P.proj (g x)) := by
    rw [l.self_of_nhds,φ.apply_symm_apply]
  obtain ⟨f,cf,ef,r⟩ := lift hg hx t
  have hf : f (g x) ∈ Q.dom := ef.symm ▸ hx
  obtain ⟨s,m⟩ := h P hp Q hq _ hg f cf hf r
  have i : Lift Q Q (φ.symm.trans φ) id x := Eventually.of_forall
    (fun y => (φ.apply_symm_apply _).symm)
  have e := same (l.trans r cg) i hf ef.symm (cf.comp cg) continuousAt_id
  obtain ⟨u,v⟩ := inverse_smooth s (b P hp _ hg _ (Q.sq _) c hc m) cg e
  refine ⟨u,fun w => ?_⟩
  have j := m (Jac g x w)
  rw [v,ef] at j
  rw [j,inv_mul_cancel_left₀ hc]

#print axioms Carries.symm
end PC3461.Original
end
