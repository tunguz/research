import PositiveGlobalRegular

/-! The positive-Λ intrinsic reduction with both axes and the full lens
label. The exceptional branch is a warped static product in the regular
chart. The rotating branch has a normalized Kerr-matched profile. -/
open Set Matrix BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.PositiveGlobal
open PC3461.Bridge PC3461.Field LensTorus Polar Walk Orbit
variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
    {a : Data H} {d : Line.Model H} {k : Track a d}
    {A : MetricAtlas H} {Λ t : ℝ} {F : H → ℝ}

/-- Warp the Gaussian radius by R=Γr. The differential dR includes
the radial one-form term. This states the pullback as a quadratic form
for all velocities, with Γ positive on the full orbit interval. -/
def Warped (k : Track a d) (F : H → ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (c : ℝ), (∀ t : ℝ, 0 < G t) ∧
    ∀ t ∈ Ioo 0 k.L, HasDerivAt G (deriv G t) t ∧
      ∀ (p : Torus) (r dv dr u : ℝ) (w : Vec),
      proper k (F (p +ᵥ k.path t)) t (G t*r) dv (G t*dr + deriv G t*u*r) u w =
        G t * (2*dv*dr+c*r^2*dv^2) + u^2 + dotProduct w (k.raw.H.gram t *ᵥ w)

theorem Static.warped (hs : Static k F) : Warped k F := by
  obtain ⟨G,c,_,hg,h⟩ := hs
  refine ⟨G ∘ k.raw.volume,c,fun t => hg _,?_⟩
  intro t ht
  obtain ⟨b,dg,f⟩ := h _ ht
  refine ⟨dg.differentiableAt.hasDerivAt,?_⟩
  intro p r dv dr u w
  rw [proper,GN,dg.deriv,b,dotProduct_zero,← f p]
  simp only [Function.comp_apply]
  ring

def KerrData (g : Gauge k Λ) : Prop :=
  let D := change g.M g.i.data
  let m := meanWarp k.raw.b D
  let u := slopeWarp k.raw.b D
  let c := charge g
  RegularSphericalData (-1) 1 (profile g) ∧
    VacuumEquations Λ (-1) 1 (profile g) ∧
    RegularAxis (-1) 1 (-1) (profile g) (axes g g.P) ∧
    RegularAxis (-1) 1 1 (profile g) (axes g g.Q) ∧
    Positive.Profile Λ m u c (profile g) ∧
    Positive.Domain Λ (|u|/m) (c/m) ∧
    ∃ R M A B : ℝ, PositiveKerr.Match Λ (|u|/m) (c/m) R M A B

theorem kerr (hl : 0 < Λ) (g : Gauge k Λ) : KerrData g :=
  ⟨regular g.regular,vacuum g.regular.interval_nonempty g.vacuum,
    (axes_regular g).1,(axes_regular g).2,parameters hl g.regular g.vacuum⟩

/-- Full five-dimensional quadratic form on regular orbits. -/
def Pulls (g : Gauge k Λ) (F : H → ℝ) : Prop :=
  ∀ y : ℝ × Vec, y.1 ∈ Ioo 0 k.L → (cylinder g y).1 ∈ Global.J ∧
    ContDiffAt ℝ ∞ (cylinder g) y ∧ Function.Bijective (fderiv ℝ (cylinder g) y) ∧
    ∀ (p : Torus) (r dv dr : ℝ) (v : ℝ × Vec),
      normalized (profile g) (charge g) (cylinder g y).1 r dv dr (fderiv ℝ (cylinder g) y v) =
        proper k (F (p +ᵥ k.path y.1)) y.1 r dv dr v.1 v.2

variable [T2Space H] [ContinuousVAdd Torus H]
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {π : W → H}

theorem classification (hl : 0 < Λ) (h : Intrinsic.HorizonEquation A Λ)
    (cov : IsCoveringMap π) (surj : Function.Surjective π) :
    ∃ (a : Data H) (_ : MetricAtlas.Rechart A a) (d : Line.Model H) (k : Track a d),
      Distance.Equation Λ k.raw ∧
      ((Static k (Intrinsic.scalar A Λ) ∧ Warped k (Intrinsic.scalar A Λ)) ∨
        ∃ (g : Gauge k Λ) (o : Model g), KerrData g ∧ Pulls g (Intrinsic.scalar A Λ) ∧
          ∀ x : H, Nonempty (FundamentalGroup H x ≃* Multiplicative (ZMod o.n))) := by
  obtain ⟨a,B,d,k,eq,pot,br⟩ := dichotomy h cov surj
  refine ⟨a,B,d,k,eq,?_⟩
  rcases br with hs|hg
  · exact Or.inl ⟨hs,hs.warped⟩
  obtain ⟨g⟩ := hg
  obtain ⟨o⟩ := model g cov surj
  refine Or.inr ⟨g,o,kerr hl g,?_,o.topology⟩
  intro y hy
  refine ⟨(point g hy).1,cylinder_smooth g hy,cylinder_bijective g hy,?_⟩
  intro p r dv dr v
  rw [pot y.1 hy p]
  exact cylinder_pull g hy hl r dv dr v

#print axioms Static.warped
#print axioms kerr
#print axioms classification
end PC3461.PositiveGlobal
end
