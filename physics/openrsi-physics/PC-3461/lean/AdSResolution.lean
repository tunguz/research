import AdSVelocity
import AdSUniform
import AdSUnique
import AdSLocal

/- Entry points for the analytic axis and local geometric results.
See ADS_VERIFICATION.md for hypotheses and the remaining global steps. -/
open Set Metric Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSResolution
open AdSOrbit AdSResponse AdSSection AdSChart

/-- All one-sided C¹ solutions with these data coincide with the
analytic germ, which also has a regular reciprocal chart. -/
theorem axis {g p κ : ℝ} (hg : 0 < g) (hp : 0 < p) (hk : 0 < κ) (K : ℝ) :
    ∃ G P Q X, Germ g p κ K G P Q ∧ Reciprocal G P Q X κ K ∧
      (∀ G' P' Q', Germ g p κ K G' P' Q' →
        G =ᶠ[𝓝 0] G' ∧ P =ᶠ[𝓝 0] P' ∧ Q =ᶠ[𝓝 0] Q') ∧
      ∀ b G' P' Q', RightGerm g p κ K b G' P' Q' →
        G =ᶠ[𝓝[>] 0] G' ∧ P =ᶠ[𝓝[>] 0] P' ∧ Q =ᶠ[𝓝[>] 0] Q' := by
  obtain ⟨G,P,Q,h⟩ := AdSEndpoint.existence hg hp hk K
  obtain ⟨X,hx⟩ := chart h hk
  obtain ⟨b,r⟩ := h.right
  exact ⟨G,P,Q,X,h,hx,fun _ _ _ => h.unique hk,fun _ _ _ _ => r.unique hk⟩

/-- The solution on a common interval, analytic inversion of the
measured position, and the analytic velocity used in matching. -/
theorem shooting (a : Data) (hg : 0 < a.1) (hp : 0 < a.2.1) (hk : 0 < a.2.2.1) :
    ∃ (F : Input → Data) (I : Input → Input) (ε : ℝ), 0 < ε ∧
      AnalyticAt ℝ F (0,a) ∧ Section F I a ∧ AnalyticAt ℝ (velocity F I) (0,a) ∧
      (∀ y ∈ ball a ε, F (0,y) = (y.1,y.2.1,y.2.2.1,0) ∧
        ∀ x ∈ Ioo (-ε) ε, Equations F y x) ∧
      (∀ᶠ y in 𝓝 a, Represents F y) ∧
      ∀ᶠ y in 𝓝 a, ∀ G P Q X,
        Germ y.1 y.2.1 y.2.2.1 y.2.2.2 G P Q → Reciprocal G P Q X y.2.2.1 y.2.2.2 →
        ∀ᶠ t in 𝓝 (0:ℝ), readAt I (measured G P X y t) = (x X t,y) ∧
          velocity F I (measured G P X y t) = z G P Q X t := by
  obtain ⟨F,ha,hr⟩ := family hg hp hk a.2.2.2
  obtain ⟨ε,he,eq⟩ := uniform_eqns hg hp hk ha hr
  obtain ⟨I,hI⟩ := invert hg hp hk ha hr
  exact ⟨F,I,ε,he,ha,hI,AdSSection.speed hI ha hg hp,eq,hr,actual hI ha hr⟩

#check AdSLocal.pair
#print axioms axis
#print axioms shooting
end PC3461.AdSResolution
end
