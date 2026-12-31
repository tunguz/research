import Magnetization.FourierDefs
import Ising.Shared.Criticality.InfraredBounds.Torus

/-! # Fourier modes and the inverse kernel on the finite cubic torus

We use the positive Laplacian, counting each positive-coordinate bond once in
its quadratic form. The character is indexed by a residue vector, independently
of the choice of centered integer representatives used in the mesh.
-/

noncomputable section
namespace Magnetization.Fourier

open Ising3D

variable {L : ℕ} [NeZero L]

/-- The nearest-neighbor Laplacian. -/
def lap (f : InfraSite L → ℝ) (x : InfraSite L) : ℝ :=
  ∑ i : Fin 3, (2 * f x - f (x + infraUnit L i) - f (x - infraUnit L i))

/-- Torus character of frequency `k`. -/
def mode (k x : InfraSite L) : ℂ := ZMod.stdAddChar (∑ i, k i * x i)

/-- Laplacian eigenvalue of a torus character. -/
def eigen (k : InfraSite L) : ℝ := 2 * ∑ i, (1 - (ZMod.stdAddChar (k i)).re)

/-- Real Green kernel. Division by zero removes the constant mode. -/
def green (x : InfraSite L) : ℝ :=
  (∑ k : InfraSite L, (mode k x).re / eigen k) / (Fintype.card (InfraSite L) : ℝ)

/-- Convolution with the Green kernel. -/
def solve (f : InfraSite L → ℝ) (x : InfraSite L) : ℝ :=
  ∑ y, green (x - y) * f y

end Magnetization.Fourier
