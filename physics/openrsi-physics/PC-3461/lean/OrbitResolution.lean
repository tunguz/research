import OrbitOverlap
import AtlasResult

/- Isometry classification in the original adapted coordinates at
a fixed negative cosmological constant. The raw metric coefficient
is evaluated on the input data. The signs of both primitive axes,
signed twist and normalization are handled by the resolutions. -/
open Set Filter Topology BiaxialHorizon
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace PC3461.Orbit
open LensTorus Global AdSGeometry

variable {H : Type*} [TopologicalSpace H] [AddAction Torus H]
  {K : Type*} [TopologicalSpace K] [AddAction Torus K]
  {Λ : ℝ} {s : Adapted H} {t : Adapted K}

/-- Positive coefficient of the base term, computed at the midpoint.
The scalar acceleration equation makes the evaluation point immaterial. -/
def Adapted.coefficient (s : Adapted H) (Λ : ℝ) : ℝ :=
  let x := (s.a+s.b)/2;
  -(deriv (deriv (PositiveReduction.Q s.d)) x + 6*Λ*s.d.gamma x)/2

def Adapted.Isometry (s : Adapted H) (t : Adapted K) (Λ : ℝ)
    (φ : (ℝ × ℝ × H) ≃ₜ (ℝ × ℝ × K)) :=
  s.Preserves t (s.coefficient Λ) (t.coefficient Λ) φ

namespace Resolution
variable (A : Resolution s Λ) (B : Resolution t Λ)
  {φ : (ℝ × ℝ × H) ≃ₜ (ℝ × ℝ × K)}

theorem coefficient : s.coefficient Λ = A.p.c := by
  have hx : (s.a+s.b)/2 ∈ Ioo s.a s.b := by constructor <;> linarith [A.p.data.ordered]
  unfold Adapted.coefficient
  dsimp only
  rw [(A.p.data.acc _ hx).deriv]
  ring

theorem atlas_iff : s.Isometry t Λ φ ↔
    Atlas.Preserves A.p.space B.p.space A.q B.q (A.conjugate B φ) := by
  rw [Adapted.Isometry,A.coefficient,B.coefficient,A.overlap_iff,
    Atlas.overlap_iff A.p.full B.p.full A.p.twisted B.p.twisted]

def Matches :=
  A.n = B.n ∧ A.p.space.K = B.p.space.K ∧ ∃ u : ℝ, u^2 = 1 ∧
    Same u A.p.space.G A.p.space.P A.p.space.Q B.p.space.G B.p.space.P B.p.space.Q ∧
    HEq B.q (if swap u then A.q⁻¹ else A.q)

theorem classification : (∃ φ, s.Isometry t Λ φ) ↔ A.Matches B := by
  rw [Matches,← Atlas.classification A.q B.q A.p.full B.p.full A.p.twisted B.p.twisted]
  constructor
  · rintro ⟨φ,h⟩
    exact ⟨A.conjugate B φ,(A.atlas_iff B).mp h⟩
  rintro ⟨ψ,h⟩
  let φ := (A.homeo.trans ψ).trans B.homeo.symm
  have e : A.conjugate B φ = ψ := by
    apply Homeomorph.ext
    intro x
    change B.homeo (B.homeo.symm (ψ (A.homeo (A.homeo.symm x)))) = ψ x
    rw [A.homeo.apply_symm_apply,B.homeo.apply_symm_apply]
  exact ⟨φ,(A.atlas_iff B).mpr (by rwa [e])⟩

#print axioms coefficient
#print axioms atlas_iff
#print axioms classification
end Resolution

/-- All profile types and all compatible angular lattices. The input
path and Killing basis specify the original metric on the regular
orbits. Both completed solid-torus charts are tested by atlas_iff. -/
theorem classification [T2Space H] [ContinuousVAdd Torus H]
    [T2Space K] [ContinuousVAdd Torus K] (s : Adapted H) (t : Adapted K)
    (neg : Λ < 0) (rs : RegularSphericalData s.a s.b s.d) (vs : VacuumEquations Λ s.a s.b s.d)
    (rt : RegularSphericalData t.a t.b t.d) (vt : VacuumEquations Λ t.a t.b t.d) :
    ∃ (A : Resolution s Λ) (B : Resolution t Λ),
      ((∃ φ, s.Isometry t Λ φ) ↔ A.Matches B) ∧
      ∀ φ, s.Isometry t Λ φ ↔
        Atlas.Preserves A.p.space B.p.space A.q B.q (A.conjugate B φ) := by
  obtain ⟨A⟩ := resolve s neg rs vs
  obtain ⟨B⟩ := resolve t neg rt vt
  exact ⟨A,B,A.classification B,fun _ => A.atlas_iff B⟩

#print axioms classification
end PC3461.Orbit
end
