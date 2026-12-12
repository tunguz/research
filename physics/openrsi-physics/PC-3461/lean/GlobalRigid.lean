import GlobalProfiles
import AdSLocal

/- From an arbitrary spacetime metric isometry in regular orbit charts
to equality of the entire normalized closed-interval profiles. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open AdSGeometry

structure PatchIso (a b : Space) (s : Set E) (f : E → E) : Prop
    extends AdSGeometry.Isometry a.chart b.chart s f where
  connected : IsConnected s
  left : ∀ x ∈ s, X x ∈ J
  right : ∀ x ∈ s, X (f x) ∈ J
  d3 : ∀ x ∈ s, ContDiffAt ℝ 3 f x
  srcPatch : ∀ x ∈ s, AdSLocal.Patch a.chart x
  tgtPatch : ∀ x ∈ s, AdSLocal.Patch b.chart (f x)

variable {a b : Space} {s : Set E} {f : E → E} {k : ℝ}

def Law (a : Space) (k : ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt a.ω (k/(a.G t*a.P t^2)) t

theorem PatchIso.leaf (h : PatchIso a b s f) (nonzero : k ≠ 0) (twist : Law a k) :
    Rel a b s f := by
  have prof : Profile b.chart :=
    ⟨b.G,(fun x => b.Q x / b.G x),b.P,b.ω,b.metric.warp,b.metric.vertical⟩
  obtain ⟨σ,_,_,vert⟩ := AdSLocal.pair h.toIsometry h.connected.isPreconnected h.d3
    a.unit b.unit h.srcPatch h.tgtPatch a.metric prof nonzero
    (fun x hx => (PositiveReduction.dif a.model.cp (h.left x hx)).differentiableAt)
    (fun x hx => twist _ (h.left x hx))
  refine ⟨⟨h.toIsometry,?_⟩,h.connected,h.left,h.right⟩
  intro x hx u hu
  have dv := (vert x hx u hu).1
  unfold D at dv
  rw [((angles σ).hasFDerivAt.comp x (h.df hx).hasFDerivAt).fderiv] at dv
  exact dv

theorem PatchIso.unitScale (h : PatchIso a b s f) (nonzero : k ≠ 0) (twist : Law a k) :
    ∃ j, j^2 = 1 ∧ Scaled a b s f 1 j := by
  obtain ⟨c,j,sc⟩ := (h.leaf nonzero twist).scaled
  obtain ⟨rfl,_,_⟩ := sc.compare
  exact ⟨j,by simpa using sc.sign,sc⟩

/-- A C³ isometry on any nonempty connected regular chart forces
global equality up to interval reversal for both homogeneous and
nonhomogeneous profiles. In the latter case it acts by this very sign
on the interval coordinate throughout its domain. -/
theorem rigid (h : PatchIso a b s f) (nonzero : k ≠ 0) (twist : Law a k) :
    a.K = b.K ∧ ∃ u : ℝ, u^2 = 1 ∧
      (∀ t ∈ I, b.G (u*t) = a.G t ∧ b.P (u*t) = a.P t ∧ b.Q (u*t) = a.Q t) ∧
      (Varying a → ∀ x ∈ s, X (f x) = u*X x ∧ D f x AdSTwist.radial = u • AdSTwist.radial) := by
  obtain ⟨j,_,sc⟩ := h.unitScale nonzero twist
  obtain ⟨_,kk,u,sg,same,coord⟩ := sc.compare
  refine ⟨kk,u,sg,same,?_⟩
  intro vary x hx
  exact ⟨(coord vary _ hx).1,by rw [sc.radial vary hx,(coord vary _ hx).2]⟩

#print axioms PatchIso.leaf
#print axioms PatchIso.unitScale
#print axioms rigid
end PC3461.Global
end
