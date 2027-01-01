import UniqueCFT.Field.MomentDeterminationMesh
import IsingI.Magnetic.Thermodynamic

/-! Common observables for the compact source approximation. -/

noncomputable section
namespace Ising3D
open MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (DSS.mean)

/-- Normalized expectation under an exponential tilt by a test function. -/
def tilted (μ : FieldLaw) (f q : RealTest) : ℝ :=
  (∫ ω : TemperedField, ω f * Real.exp (ω q) ∂μ.toMeasure) / UniqueCFT.fieldLaplace μ q

/-- Riemann mass of the test at mesh a. -/
def rvMass (a : ℝ) (f : RealTest) : ℝ :=
  ∑' x : Site, a^3 * f (latticePoint a x)

/-- Finite-volume tilted spin average, with the same multiplier in the probe and source. -/
def rvMean (a h : ℝ) (f q : RealTest) (N : ℕ) : ℝ :=
  ∑ x : ↥(box N), (h * f (latticePoint a x.val)) *
    ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mean (IsingI.Wall.J (box N))
      (fun y => h * q (latticePoint a y.val)) x

end Ising3D
