import EvansExterior
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Average a gauge generator on the two phase angles. Independent translations
of the Hopf coordinates act on the phase pair (ψ+φ/2, ψ−φ/2)/(2π).
All derivatives below are in the continuous-function norm on this compact torus.
This allows an arbitrary angle and time dependence of the generator. -/
open MeasureTheory TopologicalSpace Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace PC3461.Evans.Geometry

abbrev Angles := AddCircle (1:ℝ) × AddCircle (1:ℝ)
abbrev Profile := C(Angles, ℝ)
abbrev Tangent := Fin 4

private abbrev haar := Measure.addHaarMeasure (⊤ : PositiveCompacts Angles)
private theorem haar_one : haar.real univ = 1 := by
  have h : haar univ = 1 := Measure.addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts Angles))
  simp [Measure.real, h]

private theorem integ (q : Profile) : Integrable q haar :=
  q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def meanLinear : Profile →ₗ[ℝ] ℝ where
  toFun q := ∫ a, q a ∂haar
  map_add' p q := integral_add (integ p) (integ q)
  map_smul' c p := integral_smul c p

def mean : Profile →L[ℝ] ℝ :=
  meanLinear.mkContinuous 1 fun q => by
    have h := norm_integral_le_of_norm_le_const (μ := haar)
      (Eventually.of_forall (fun a => q.norm_coe_le_norm a))
    rw [haar_one, mul_one] at h
    rw [one_mul]
    exact h

@[simp] theorem mean_const (x : ℝ) : mean (ContinuousMap.const Angles x) = x := by
  change (∫ _a : Angles, x ∂haar) = x
  rw [integral_const, haar_one, one_smul]

def translate (q : Profile) (r : Angles) : Profile :=
  ⟨fun a => q (r+a), q.continuous.comp (continuous_const.add continuous_id)⟩

theorem mean_translate (q : Profile) (r : Angles) : mean (translate q r) = mean q :=
  integral_add_left_eq_self (μ := haar) q r

theorem mean_deriv {f : ℝ → Profile} {q : Profile} {x : ℝ} (h : HasDerivAt f q x) :
    HasDerivAt (fun t => mean (f t)) (mean q) x :=
  mean.hasFDerivAt.comp_hasDerivAt x h

theorem mean_rotation_zero {f q : Profile} {r : ℝ → Angles}
    (h : HasDerivAt (fun t => translate f (r t)) q 0) : mean q = 0 := by
  have g := mean_deriv h
  simp only [mean_translate] at g
  exact g.unique (hasDerivAt_const 0 (mean f))

def hopf (a : ℝ) : Angles :=
  (↑(a/(2*Real.pi)), ↑(a/(2*Real.pi)))

def azimuth (a : ℝ) : Angles :=
  (↑(a/(4*Real.pi)), ↑(-a/(4*Real.pi)))

/-- A tangentially differentiable component in the open latitude chart.
The derivative order is τ, ψ, μ, φ. The radial variable is t = y/x. -/
structure Field where
  val : ℝ → ℝ → ℝ → Profile
  D : Tangent → ℝ → ℝ → ℝ → Profile
  time : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    HasDerivAt (fun u => val t u μ) (D 0 t τ μ) τ
  psi : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    HasDerivAt (fun h => translate (val t τ μ) (hopf h)) (D 1 t τ μ) 0
  lat : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    HasDerivAt (fun u => val t τ u) (D 2 t τ μ) μ
  phi : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    HasDerivAt (fun h => translate (val t τ μ) (azimuth h)) (D 3 t τ μ) 0

theorem Field.mean_psi (F : Field) (t τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (F.D 1 t τ μ) = 0 := mean_rotation_zero (F.psi t τ μ hm)

theorem Field.mean_phi (F : Field) (t τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (F.D 3 t τ μ) = 0 := mean_rotation_zero (F.phi t τ μ hm)

/-- Equality of the angular averages at two radii also fixes the averages
of all four tangential derivatives there. -/
theorem Field.mean_d_eq (F : Field) (t s : ℝ)
    (h : ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, mean (F.val t τ μ) = mean (F.val s τ μ))
    (i : Tangent) (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (F.D i t τ μ) = mean (F.D i s τ μ) := by
  fin_cases i
  · exact (mean_deriv (F.time t τ μ hm)).unique
      ((mean_deriv (F.time s τ μ hm)).congr_of_eventuallyEq
        (Eventually.of_forall (fun u => h u μ hm)))
  · exact (F.mean_psi t τ hm).trans (F.mean_psi s τ hm).symm
  · exact (mean_deriv (F.lat t τ μ hm)).unique
      ((mean_deriv (F.lat s τ μ hm)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Ioo.mem_nhds hm) (fun u hu => h τ u hu)))
  · exact (F.mean_phi t τ hm).trans (F.mean_phi s τ hm).symm

theorem Field.mean_d_zero (F : Field) (t : ℝ)
    (h : ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, mean (F.val t τ μ) = 0)
    (i : Tangent) (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (F.D i t τ μ) = 0 := by
  fin_cases i
  · exact (mean_deriv (F.time t τ μ hm)).unique
      ((hasDerivAt_const τ (0:ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall (fun u => h u μ hm)))
  · exact F.mean_psi t τ hm
  · exact (mean_deriv (F.lat t τ μ hm)).unique
      ((hasDerivAt_const μ (0:ℝ)).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Ioo.mem_nhds hm) (fun u hu => h τ u hu)))
  · exact F.mean_phi t τ hm

#print axioms mean_translate
#print axioms mean_rotation_zero
#print axioms Field.mean_d_eq
#print axioms Field.mean_d_zero
end PC3461.Evans.Geometry
