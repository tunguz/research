import EvansCutoffPeriods

/-! Descend ordinary derivatives in the lifted phase coordinates to
jointly continuous partial derivatives on the compact torus. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Geometry

theorem phase_partial {c : ℝ × ℝ → Angles} (hs : Function.Surjective c)
    (ho : IsOpenMap (fun p : ℝ × (ℝ × ℝ) => (p.1,c p.2)))
    {f : ℝ → Profile} {q : Profile} {x : ℝ} (D : ℝ → Angles → ℝ)
    (he : ∀ a, D x a = q a)
    (hd : ∀ᶠ z in 𝓝 x, ∀ a : ℝ × ℝ, HasDerivAt (fun r => f r (c a)) (D z (c a)) z)
    (hc : ∀ a : ℝ × ℝ, ContinuousAt (fun p : ℝ × (ℝ × ℝ) => D p.1 (c p.2)) (x,a)) :
    Partial f q x := by
  refine ⟨D,he,?_,?_⟩
  · filter_upwards [hd] with z hz
    intro b
    obtain ⟨a,rfl⟩ := hs b
    exact hz a
  intro b
  obtain ⟨a,rfl⟩ := hs b
  change Tendsto (fun p : ℝ × Angles => D p.1 p.2) (𝓝 (x,c a)) (𝓝 (D x (c a)))
  exact Tendsto.mono_left (tendsto_map'_iff.mpr (hc a).tendsto)
    (isOpenMap_iff_nhds_le.mp ho (x,a))

#print axioms phase_partial
end PC3461.Evans.Geometry
