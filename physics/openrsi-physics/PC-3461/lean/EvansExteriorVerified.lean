import EvansResponseGrowth
import EvansCutoffPeriods
import EvansCutoffPolarMatrix
import EvansIngoingOrientation
import EvansIngoingSeed
import EvansReflectChart

/-! A growing linearized vacuum metric on the extremal equal-spin
Kerr–AdS exterior, with a single choice of gauge. All conditions below
are expressed in coordinates. The horizon is approached from outside
and reflectivity means fixed Dirichlet data at conformal infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Set Filter Topology Matrix
open scoped ContDiff
noncomputable section
namespace PC3461.Evans
open Symbol

def RegularAxes (s : Rate) (H : MetricField) : Prop :=
  ∀ σ : ℝ, σ^2 = 1 → ∃ D : Polar.Coord → Square,
    (∀ i j, ContDiffOn ℝ ∞ (fun x => D x i j) Polar.disk) ∧
    (∀ x, (D x)ᵀ = D x) ∧
    ∀ x ∈ Polar.disk, 0 < Polar.radius x → ∀ p : Domain,
      p.r = x 4 → p.m = Polar.lat σ x → p.w = w s →
      D x = (Polar.diskJac σ x)ᵀ * H (x 0) p * Polar.diskJac σ x

theorem cutoff_axes {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    RegularAxes s (cutoffField s a b g) := by
  intro σ hσ
  refine ⟨Polar.diskTensor s a b g σ,Polar.diskTensor_smooth h hσ,
    Polar.diskTensor_symm s a b g σ,?_⟩
  intro x hx hr p hy hm hw
  rcases p with ⟨⟨r,u,m⟩,_,_,_⟩
  change r = _ at hy
  change m = _ at hm
  change u = _ at hw
  subst r m u
  exact Polar.diskTensor_agrees s a b g hσ hx hr

def Ingoing (H : Future.Coord → Square) : Prop :=
  ∃ G : Future.Coord → Square,
    (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) Future.collar) ∧
    (∀ x ∈ Future.collar, 0 < x 4 → Future.pullback H x = G x) ∧
    Future.SmoothCaps G ∧
    ∀ v ψ φ : ℝ, ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧
      G (Future.sectionPoint v ψ φ 0) i.castSucc j.castSucc ≠ 0

theorem cutoff_ingoing {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    Ingoing (chartLift s (cutoffField s a b g)) := by
  obtain ⟨G,hG,he,hp⟩ := Future.polar_cutoff h
  exact ⟨G,hG,he,hp,Future.horizon_nonzero h (fun i j => (hG i j).continuousOn) he⟩

def BoundaryCaps (s : Rate) (b : Amplitude) : Prop :=
  ∀ σ : ℝ, σ^2 = 1 → ∀ v : Reflect.Coord, ∀ ε : ℝ,
    ContDiffOn ℝ ∞ (fun x => Reflect.polarExtension s b ε σ x v) Reflect.patch ∧
    ContDiffOn ℝ ∞ (fun x => Reflect.polarCoeff s b σ x v) Reflect.patch ∧
    (∀ x ∈ Reflect.patch, 0 < Polar.radius x →
      Reflect.polarExtension s b ε σ x v =
        Polar.angular σ x v ⬝ᵥ (Reflect.spatialBlock s b ε (Reflect.diskPoint σ x) *ᵥ
          Polar.angular σ x v) + Reflect.normal (x 4) * v 4 ^ 2) ∧
    (∀ x, x 4 = 0 → Reflect.polarExtension s b ε σ x v = Reflect.polarBase σ x v)

theorem boundary_caps (s : Rate) (b : Amplitude) : BoundaryCaps s b :=
  fun σ hσ v ε => ⟨Reflect.polarExtension_smooth hσ v s b ε,
    Reflect.polarCoeff_smooth hσ v s b,fun _ hx hr => Reflect.polar_agrees hσ hx hr s b ε v,
    fun x hr => Reflect.polar_source s b ε σ x v hr⟩

/-- A coordinate mode. The same H is used for the field equations,
horizon pullback, conformal compactification and gauge comparison. -/
structure ExteriorMode (s : Rate) (H : MetricField) : Prop where
  vacuum : solvesEinstein (chartLift s H)
  symmetric : ∀ x ∈ chartInterior, (chartLift s H x)ᵀ = chartLift s H x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => chartLift s H x i j) chartInterior
  axes : RegularAxes s H
  horizon : Ingoing (chartLift s H)
  reflecting : ∃ b : Amplitude, b ≠ 0 ∧ Reflect.Reflecting s b H ∧ BoundaryCaps s b ∧
    (∀ x ∈ Reflect.strip, 0 < x 4 → ∀ ε : ℝ,
      (x 4)^2 • ((Reflect.jac x)ᵀ *
        (kerrChart (Reflect.physical x) + ε • chartLift s H (Reflect.physical x)) *
          Reflect.jac x) = Matrix.of (Reflect.extension s b ε x)) ∧
    ∃ x ∈ Reflect.strip, x 4 = 0 ∧ ∃ i j, Reflect.coefficient s b x i j ≠ 0 ∧
      Tendsto (fun T => |Reflect.coefficient s b (elapse x T) i j|) atTop atTop
  no_generator : ∀ d ∈ Ioc (0:ℝ) 1, ∀ F : Geometry.Generator d, ¬ F.generates s H
  separated : ∀ T (p : Domain), p.w = w s → H (Kerr.ω*T) p = Real.exp (s.val*T) • H 0 p
  unbounded : InteriorGrowth s H

theorem exterior_mode {s : Rate} {a b g : Amplitude} (h : GrowingField s a b g) :
    ExteriorMode s (cutoffField s a b g) := by
  have hb := Reflect.cutoff_reflecting h.matched
  exact ⟨cutoff_solves h,fun _ hx => Polar.cutoff_symm s a b g _ _ (chartPoint_eq s hx).2.2,
    cutoffField_smooth h.matched,cutoff_axes h,cutoff_ingoing h,
    ⟨b,h.outer_ne,hb,boundary_caps s b,fun _ hx hr => hb.chart hx hr,
      boundary_growth h.outer_ne⟩,
    fun _ hd => cutoff_no_generator h hd,cutoff_time s a b g,cutoff_growth h⟩

/-- Existence of an exponentially growing biaxial metric perturbation
for the stated boundary-value problem. No endpoint, gauge or numerical
estimate is assumed in this theorem. -/
theorem verified_kerr_instability :
    ∃ s : Rate, s.val ∈ Ioo lo hi ∧ 0 < s.val ∧
      354584 / 1000 < 1 / s.val ∧ 1 / s.val < 354585 / 1000 ∧
      ∃ H : MetricField, ExteriorMode s H := by
  obtain ⟨s,a,b,g,h⟩ := verified_field
  obtain ⟨hl,hr,_⟩ := time_scale h.in_bracket
  exact ⟨s,h.in_bracket,bracket.1.trans h.in_bracket.1,hl,hr,_,exterior_mode h⟩

#print axioms cutoff_axes
#print axioms cutoff_ingoing
#print axioms boundary_caps
#print axioms exterior_mode
#print axioms verified_kerr_instability
end PC3461.Evans
