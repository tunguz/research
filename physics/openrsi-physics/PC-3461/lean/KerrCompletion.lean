import KerrAtlas
import KerrRaw

/- A joint analytic extension of the physical near-horizon pullback
in each full quotient chart. The regular expression is independent
of the angular branch. Every filling gives the same value at ε=0. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Kerr
open Global AdSGeometry Atlas

theorem completion (p : Horizon) {s : ℝ} (hs : s^2=1) :
    ∃ F : State → ℝ,
      (∀ x ∈ dom, ∀ u : E, AnalyticAt ℝ F (0,x,u)) ∧
      (∀ (A : Filling p.frame.space s), ∀ x ∈ dom, ∀ u, F (0,x,u) = A.field x u) ∧
      (∀ (A : Filling p.frame.space s), ∀ x ∈ dom, ∀ u,
        Tendsto F (𝓝 (0,x,u)) (𝓝 (A.field x u))) ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ x ∈ dom, 0 < p.r+ε*(r x/p.c) → 0<Disk.t (plane x) →
        ∀ χ ψ : ℝ, Disk.moved χ (plane x) ∈ Complex.slitPlane → ∀ u,
          let f := localMap p s χ ψ ε
          F (ε,x,u) = -p.Λ*ambient p (f x) (D f x u) := by
  obtain ⟨d⟩ := signs p
  have h (x) (hx : x ∈ dom) (u) : AnalyticAt ℝ (d.disk s) (0,x,u) :=
    d.analytic hs hx (Signs.positive p x u)
  refine ⟨d.disk s,h,fun A x hx u => d.at_zero hs A hx u,?_,?_⟩
  · intro A x hx u
    rw [← d.at_zero hs A hx u]
    exact (h x hx u).continuousAt.tendsto
  intro ε he x hx hr hz χ ψ hc u
  exact d.nonzero hs hx hz hc ψ he u (sq_pos_of_pos hr)

#print axioms completion
end PC3461.Kerr
end
