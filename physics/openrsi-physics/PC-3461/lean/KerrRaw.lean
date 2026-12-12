import KerrLocal
import KerrPullback
import NegativeClassification

/- Identification and exclusion directly from the original smooth
orbit data on an arbitrary nondegenerate volume interval. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace PC3461.Kerr
open Global
variable {m n : ℕ} [NeZero m] [NeZero n] {Λ a b : ℝ} {d : OrbitData}

theorem affine_frame (f : Norm.Frame Λ a b d) :
    (∃ μ s : ℝ, EqOn d.gamma (G μ s) (Icc a b)) ↔ ∃ μ s : ℝ, EqOn f.space.G (G μ s) I := by
  have hα := f.alpha_pos
  have hc := f.pc
  have hl := f.neg.ne
  constructor
  · rintro ⟨μ,s,h⟩
    refine ⟨-Λ*(μ+s*(a+1/Norm.Frame.α a b))/f.c,
      -Λ*s/Norm.Frame.α a b/f.c,fun x hx => ?_⟩
    change -Λ*d.gamma (Norm.Frame.φ a b x)/f.c = _
    rw [h ((f.closed x).mpr hx),G,G,Norm.Frame.φ]
    ring
  rintro ⟨μ,s,h⟩
  refine ⟨(μ-s*(Norm.Frame.α a b*a+1))*f.c/(-Λ),
    s*Norm.Frame.α a b*f.c/(-Λ),fun x hx => ?_⟩
  have hx' : Norm.Frame.ψ a b x ∈ I := by rw [← f.closed,f.right]; exact hx
  have h' : -Λ*d.gamma (Norm.Frame.φ a b (Norm.Frame.ψ a b x))/f.c =
    μ+s*Norm.Frame.ψ a b x := h hx'
  rw [f.right,Norm.Frame.ψ,div_eq_iff hc.ne'] at h'
  rw [G]
  field_simp
  linear_combination -h'

theorem raw (hl : Λ < 0) (reg : RegularSphericalData a b d) (vac : VacuumEquations Λ a b d) :
    ∃ f : Norm.Frame Λ a b d, ∀ (n : ℕ) [NeZero n] (q : (ZMod n)ˣ),
      let affine := ∃ μ s : ℝ, EqOn d.gamma (G μ s) (Icc a b)
      (affine ↔ ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Spacetime q ≃ₜ Spacetime q,
        Atlas.Preserves f.space p.frame.space q q φ) ∧
      (affine ↔ ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Global.Horizon q ≃ₜ Global.Horizon q,
        Pair.Preserves f.space p.frame.space q q φ) ∧
      (affine ↔ ∃ p : Horizon, p.Λ = Λ ∧ ∃ φ : Throat.Map q q, φ.source.Nonempty ∧
        Throat.AtlasTest f.space p.frame.space φ) := by
  obtain ⟨f⟩ := Norm.exists_frame hl reg vac
  exact ⟨f,fun _ _ q => ⟨(affine_frame f).trans (isometric hl f.full f.twisted q),
    (affine_frame f).trans (horizon_iff hl f.full f.twisted q),
    (affine_frame f).trans (local_iff hl f.full f.twisted q)⟩⟩

theorem non_kerr (hl : Λ < 0) :
    ∃ d : OrbitData, RegularSphericalData (-1) 1 d ∧ VacuumEquations Λ (-1) 1 d ∧
      (¬ ∃ μ s : ℝ, EqOn d.gamma (G μ s) I) ∧
      ∀ (f : Norm.Frame Λ (-1) 1 d) (p : Horizon)
        (m n : ℕ) [NeZero m] [NeZero n] (q : (ZMod m)ˣ) (w : (ZMod n)ˣ),
        ¬ ∃ φ : Throat.Map q w, φ.source.Nonempty ∧ Throat.AtlasTest f.space p.frame.space φ := by
  obtain ⟨d,r,v,na⟩ := Negative.non_affine hl
  refine ⟨d,r,v,na,?_⟩
  rintro f p m n hm hn q w ⟨φ,src,iso⟩
  exact na ((affine_frame f).mpr (local_necessary f.full f.twisted p src iso))

#print axioms affine_frame
#print axioms raw
#print axioms non_kerr
end PC3461.Kerr
end
