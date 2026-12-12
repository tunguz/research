import OrbitPull

/- The raw projection uses only the input interval, section, action
and angular Killing basis. Its definition is independent of the
normalized metric and of the resulting lens label. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

structure Adapted (H : Type*) [TopologicalSpace H] [AddAction Torus H] where
  a : ℝ
  b : ℝ
  d : OrbitData
  P : Rod
  Q : Rod
  B : Basis
  h : Diagram P Q H
  left : RegularAxis a b a d (B (vector P))
  right : RegularAxis a b b d (B (vector Q))

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {K : Type*} [TopologicalSpace K] [AddAction Torus K]
  {Λ : ℝ} (s : Adapted H) (t : Adapted K)

namespace Adapted

def openChart := {x : E | ξ x ∈ Ioo s.a s.b}

theorem isOpen : IsOpen s.openChart := isOpen_Ioo.preimage ξ.continuous

def phase (x : E) : ℝ × ℝ :=
  s.B.symm ![θ x / (2*Real.pi),η x / (2*Real.pi)]

def position (x : E) : Segment :=
  let y := Norm.Frame.ψ s.a s.b (ξ x)
  if h : y ∈ I then ⟨y,h⟩ else ⟨0,by constructor <;> norm_num⟩

def project (x : E) : ℝ × ℝ × H :=
  (v x,r x,LensLattice.reduce (s.phase x) +ᵥ s.h.path (s.position x))

theorem repack (p : Norm.Frame Λ s.a s.b s.d) {x : E} (hx : ξ x ∈ Icc s.a s.b) :
    shift (v x,r x,Norm.Frame.φ s.a s.b (s.position x).val,0,0) (s.B (s.phase x)) = x := by
  have h : Norm.Frame.ψ s.a s.b (ξ x) ∈ I := (p.closed _).mp (by rwa [p.right])
  have e : (s.position x).val = Norm.Frame.ψ s.a s.b (ξ x) := by simp [position,h]
  rw [e,p.right,phase,LinearEquiv.apply_symm_apply]
  apply coords
  · rw [shift_v]; rfl
  · rw [shift_r]; rfl
  · rw [shift_x]; rfl
  · rw [shift_theta,show θ (v x,r x,ξ x,0,0) = 0 from rfl]
    simp; field_simp
  rw [shift_eta,show η (v x,r x,ξ x,0,0) = 0 from rfl]
  simp; field_simp

/-- Metric test on continuous representatives where both original
angular charts are regular, without any imposed action on the axes. -/
def Preserves (c c' : ℝ) (φ : (ℝ × ℝ × H) → (ℝ × ℝ × K)) : Prop :=
  ∀ x ∈ s.openChart, ∀ f : E → E, ContinuousAt f x → f x ∈ t.openChart →
    (∀ᶠ y in 𝓝 x, t.project (f y) = φ (s.project y)) →
    ContDiffAt ℝ 3 f x ∧ ∀ u w,
      Norm.metric s.d c x u w = Norm.metric t.d c' (f x) (D f x u) (D f x w)
end Adapted

structure Resolution (s : Adapted H) (Λ : ℝ) where
  p : Norm.Frame Λ s.a s.b s.d
  n : ℕ
  [nz : NeZero n]
  q : (ZMod n)ˣ
  F : H ≃ₜ Horizon q
  order : (det s.P s.Q).natAbs = n
  lattice : angularLattice s.B = p.periods q
  rep : ∀ x : E, ξ x ∈ Icc s.a s.b → spacetime p F (s.project x) = p.project q x

attribute [instance] Resolution.nz

theorem resolve [T2Space H] [ContinuousVAdd Torus H] (neg : Λ < 0)
    (reg : RegularSphericalData s.a s.b s.d) (vac : VacuumEquations Λ s.a s.b s.d) :
    Nonempty (Resolution s Λ) := by
  obtain ⟨p,n,nz,q,F,en,lat,_,_,_,e⟩ := framed s.h s.left s.right neg reg vac
  refine ⟨⟨p,n,q,F,en,lat,fun x hx => ?_⟩⟩
  exact (e (v x) (r x) (s.position x) (s.phase x)).trans (congrArg (p.project q) (s.repack p hx))

variable {s t}
namespace Resolution
variable (A : Resolution s Λ) (B : Resolution t Λ)

def homeo : (ℝ × ℝ × H) ≃ₜ Spacetime A.q := spacetime A.p A.F

def conjugate (φ : (ℝ × ℝ × H) ≃ₜ (ℝ × ℝ × K)) : Spacetime A.q ≃ₜ Spacetime B.q :=
  (A.homeo.symm.trans φ).trans B.homeo

theorem original {x : E} (hx : x ∈ s.openChart) :
    A.homeo (s.project x) = projection A.p.space A.q (A.p.change x) :=
  A.rep x (Ioo_subset_Icc_self hx)

theorem normalized {x : E} (hx : x ∈ band) :
    A.homeo.symm (projection A.p.space A.q x) = s.project (A.p.undo x) := by
  apply A.homeo.injective
  rw [A.homeo.apply_symm_apply,A.original (original_mem A.p hx),A.p.right_inverse]

#print axioms original
#print axioms normalized
end Resolution
#print axioms Adapted.repack
#print axioms resolve
end PC3461.Orbit
end
