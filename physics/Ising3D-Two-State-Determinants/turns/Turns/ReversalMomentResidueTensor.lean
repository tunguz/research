import Turns.ReversalWalkTensor

/-!
# The last pole in the invariant tensor

We work polynomially over any commutative ring. The coordinate r below is
the original half reversal trace, so x = 1 - 2r. The coordinates j and g
are J/2 and γ/2. Working this way avoids division by two, and the factors
are kept with denominators Dₓ cleared.
-/

namespace Turns.LastPole.Tensor
open ReversalTensor
variable {R : Type*} [CommRing R]

def point (r j q p e g b : R) : Fin 8 → R :=
  ![2 - 2*r,b,r,1 - 2*r + p + j,e,b+q,2*r*(1-r)+j-p,g-q+2*e]

def Dx (x τ d : R) := (1-x)^2 + x*(1-x)*τ + x*d
def Wn (τ d : R) := τ^2 - 2*(2-τ)*d + d^2

def Hn (x j p e τ d : R) :=
  d * Dx x τ d + (2*p+8*e)*(1-τ)*(Dx x τ d + 2*j*(1-τ)) +
    (p+2*e)*Wn τ d + j*(τ^2 + d^2 - 2*d)

def Un (x j q e γ b τ d : R) :=
  (γ*(1-τ) + b*(τ-d)) * (Dx x τ d + 2*j*(1-τ)) + (q-e)*Wn τ d

def Δ (x j τ : R) := 1 + (4*j - 2*x^2)*(1-τ) + (x^2+2*j)^2*(1-τ)^2

theorem pole_beta (r j q p e g b : R) :
    beta (restore (point r j q p e g b)) = (1-2*r)^2 + 2*j := by
  simp [beta,restore,point]; ring

theorem pole_alpha (r j q p e g b : R) :
    alpha (restore (point r j q p e g b)) = 2*(1-2*r) := by
  simp [alpha,restore,point]; ring

theorem pole_delta (r j q p e g b τ : R) :
    delta (alpha (restore (point r j q p e g b))) (beta (restore (point r j q p e g b)))
      (1-τ) = Δ (1-2*r) j τ := by
  rw [pole_alpha, pole_beta, delta, Δ]
  ring

set_option maxHeartbeats 1800000 in
theorem pole_H (r j q p e g b τ d : R) :
    ReversalTensor.H (restore (point r j q p e g b)) (1-τ) (2-τ-d) =
      Hn (1-2*r) j p e τ d := by
  rw [ReversalTensor.H, pole_alpha, pole_beta]
  simp [restore, point, factor, ReversalTensor.omega, Hn, Dx, Wn]
  ring

set_option maxHeartbeats 1800000 in
theorem pole_F (r j q p e g b τ d : R) :
    ReversalTensor.F (restore (point r j q p e g b)) (1-τ) (2-τ-d) =
      Hn (1-2*r) j p e τ d + Un (1-2*r) j q e (2*g) b τ d := by
  rw [ReversalTensor.F, xi, pole_alpha, pole_beta]
  simp [restore, point, factor, diff, Hn, Un, Dx, Wn]
  ring

def core (h u : Fin 3 → R) :=
  h 0 * h 1 * h 2 - (h 0 * u 1 * u 2 + h 1 * u 2 * u 0 + h 2 * u 0 * u 1)
    - 2 * u 0 * u 1 * u 2

def numerator (h u d : Fin 3 → R) (e δ : R) :=
  core h u - e * δ * ((d 0 - d 1)^2 * (h 2 + u 2) + (d 1 - d 2)^2 * (h 0 + u 0)
    + (d 2 - d 0)^2 * (h 1 + u 1))

private theorem tensor_eq (h u d : Fin 3 → R) (e δ τ : R) :
    tensor (fun i => h i + u i) h (fun i => 2-τ-d i) e δ = numerator h u d e δ := by
  unfold tensor numerator core
  ring

/-- The tensor determinant at the last pole, before removing the three
straight factors and the Dₓ factors. -/
theorem pole_tensor (r j q p e g b τ : R) (d : Fin 3 → R) :
    invariantTensor (restore (point r j q p e g b)) (1-τ) (fun i => 2-τ-d i) =
      numerator (fun i => Hn (1-2*r) j p e τ (d i))
        (fun i => Un (1-2*r) j q e (2*g) b τ (d i)) d e (Δ (1-2*r) j τ) := by
  simp only [invariantTensor, pole_F, pole_H, pole_delta]
  exact tensor_eq _ _ _ _ _ _

end Turns.LastPole.Tensor
