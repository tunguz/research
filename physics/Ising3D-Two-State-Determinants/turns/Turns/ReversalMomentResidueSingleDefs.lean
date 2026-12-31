import Turns.ReversalMomentResidueSingle

/-!
# Constant and linear parts in the inverse of the first axis

All quantities are polynomial over the base ring. In this notation the
numerator on the face is E + Y (A₀ W² + A₁ W + A₂), so the signed root
coefficients are obtained by dividing the negatives of the A's by E.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone.SingleFace
open PowerSeries LastPole.Tensor
open scoped Polynomial

variable {R B : Type*} [CommRing R] [CommRing B]

def polynomial (ι : R →+* B) (d₂ d₃ : B) : SingleFace R B[X] :=
  ⟨Polynomial.C.comp ι, Polynomial.X, Polynomial.C d₂, Polynomial.C d₃⟩

def marker (ι : R →+* B) (x : R) : B⟦X⟧ := C (ι x) * X

def H (x j d : R) := (1-x)^2 + x*d + j*(d-2)
def U (q d : R) := q*(d-4)

def V (x j q d₂ d₃ : R) := H x j d₂ * H x j d₃ - U q d₂ * U q d₃
def T (x j q d₂ d₃ : R) :=
  H x j d₂ * U q d₃ + H x j d₃ * U q d₂ + 2*U q d₂ * U q d₃

def E (x j q d₂ d₃ : R) :=
  ((1-x)^2 - 2*j) * V x j q d₂ d₃ + 4*q * T x j q d₂ d₃
def A₂ (x j q d₂ d₃ : R) := j * V x j q d₂ d₃ - q * T x j q d₂ d₃
def A₁ (x j q b d₂ d₃ : R) := -b * ((1-x)^2 + 2*j) * T x j q d₂ d₃
def A₀ (x j q p e g d₂ d₃ : R) :=
  (2*p+8*e) * ((1-x)^2 + 2*j) * V x j q d₂ d₃ -
    2*g * ((1-x)^2 + 2*j) * T x j q d₂ d₃ -
    e * Δ x j 0 * (d₂ * (H x j d₃ + U q d₃) + d₃ * (H x j d₂ + U q d₂))

def affine (x j q p e g b d₂ d₃ Y W : R) :=
  E x j q d₂ d₃ + Y * (A₀ x j q p e g d₂ d₃ * W^2 +
    A₁ x j q b d₂ d₃ * W + A₂ x j q d₂ d₃)

end Turns.ReversalMoment.Cone.SingleFace
