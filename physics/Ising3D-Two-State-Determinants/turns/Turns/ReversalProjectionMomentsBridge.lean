import Turns.ReversalProjectionMomentsSymmetry
import Turns.ReversalRepeatDegreeTensor

/-!
# The projected quotient as the repeated-root determinant

All evaluations below act only on finite Laurent polynomials. In particular,
we do not evaluate a formal power series at a non-topologically-nilpotent
argument. The same polynomial is evaluated in the two-scale series ring
and in the ring with X a unit and Y = ρ X.
-/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Input

open PowerSeries RepeatDegree

variable {R U : Type*} [CommRing R] [CommRing U]

/- Finite polynomial formulas, with t marking the total degree in p,q,E. -/
namespace Formula
variable (D : Input R) (φ : Phases R →+* U) (y t : U)

def scalar : R →+* U := φ.comp AddMonoidAlgebra.singleZeroRingHom

theorem scalar_const (a : R) : φ (const a) = scalar φ a := rfl

def L (j : Fin 3) : U :=
  1 + y * φ (const (D.ρ * D.M^2) - const D.M * D.w j)

def H (j : Fin 3) : U :=
  L D φ y j + y * (φ (const (D.p + 2 * D.ρ * D.E) * D.S j - const (2 * D.p)) * t)

def F (j : Fin 3) : U :=
  L D φ y j + y * φ (const D.B * D.w j + const D.ℓ) +
    y * (φ (const (D.p + D.q + D.ρ * D.E) * D.S j - const (2 * D.p + 2 * D.q)) * t)

def pairTerm (j k : Fin 3) : U :=
  y^2 * (φ (const (D.E * (1 - D.a₀)^2) * D.pair j k) * t)

def delta (j k n : Fin 3) : U :=
  (H D φ y t j - F D φ y t j) * F D φ y t k * F D φ y t n -
    pairTerm D φ y t j k * F D φ y t n

def value : U :=
  F D φ y t 0 * F D φ y t 1 * F D φ y t 2 +
    delta D φ y t 0 1 2 + delta D φ y t 1 2 0 + delta D φ y t 2 0 1

/-- The exact polynomial whose logarithm was projected in `Input.log_tensor`. -/
theorem value_series :
    value D (C.comp C : Phases R →+* Double R) X (C X) = D.quotient := by
  simp only [value, delta, pairTerm, F, H, L, quotient, Input.delta, Input.F, Input.H,
    Input.L, zeroTerm, firstTerm, map_mul C, RingHom.comp_apply]

variable (x : U)

def z (j : Fin 3) : U := x * φ (D.w j)
def rem (j : Fin 3) : U := x * φ (D.S j)

theorem axis (hx : x * scalar φ D.a₀ = 1) (j : Fin 3) :
    1 + x - z D φ x j = x * φ (V j) := by
  simp only [z, w, map_sub, scalar_const, map_add, map_one]
  linear_combination -hx

theorem inverse (j : Fin 3) : φ (V j) * φ (W j) = 1 := by
  rw [← map_mul, VW, map_one]

theorem rem_identity (hx : x * scalar φ D.a₀ = 1) (j : Fin 3) :
    (1 + x - z D φ x j) * rem D φ x j = (z D φ x j - 2*x)^2 := by
  rw [axis D φ x hx]
  simp only [rem, z, S, map_mul, map_pow, map_sub, scalar_const, map_ofNat]
  linear_combination x^2 * (φ (D.w j) - 2)^2 * inverse φ j

theorem unit_axis (hx : x * scalar φ D.a₀ = 1) (j : Fin 3) :
    IsUnit (1 + x - z D φ x j) := by
  rw [axis D φ x hx]
  exact (IsUnit.of_mul_eq_one _ hx).mul (IsUnit.of_mul_eq_one _ (inverse φ j))

theorem pair_identity (hx : x * scalar φ D.a₀ = 1) (j k : Fin 3) :
    Algebraic.crossTerm x (z D φ x j) (z D φ x k) (rem D φ x j) (rem D φ x k) =
      (1-x)^2 * φ (D.pair j k) := by
  apply ((unit_axis D φ x hx j).mul (unit_axis D φ x hx k)).mul_left_cancel
  rw [Algebraic.pair_axis _ _ _ _ _ (rem_identity D φ x hx j) (rem_identity D φ x hx k),
    axis D φ x hx, axis D φ x hx]
  simp only [z, pair, map_mul, map_pow, map_sub]
  have h : φ (V j) * φ (V k) * (φ (W j) * φ (W k)) = 1 := by
    rw [mul_mul_mul_comm, inverse, inverse, mul_one]
  linear_combination -x^2 * (1-x)^2 * (φ (D.w j) - φ (D.w k))^2 * h

theorem scaled_pair (hx : x * scalar φ D.a₀ = 1)
    (hy : y = scalar φ D.ρ * x) (j k : Fin 3) :
    (t * scalar φ D.E) * scalar φ D.ρ ^ 2 *
      Algebraic.crossTerm x (z D φ x j) (z D φ x k) (rem D φ x j) (rem D φ x k) =
    pairTerm D φ y t j k := by
  have he : (1-x)^2 = x^2 * (1-scalar φ D.a₀)^2 := by
    rw [← mul_pow, mul_sub, mul_one, hx]
    ring
  rw [pair_identity D φ x hx, he, hy]
  simp only [pairTerm, map_mul, scalar_const, map_pow, map_sub, map_one]
  ring

theorem scaled_H (hy : y = scalar φ D.ρ * x) (j : Fin 3) :
    Algebraic.H (scalar φ D.M) (scalar φ D.M + t * scalar φ D.p)
      (t * scalar φ D.E) (scalar φ D.ρ) x (z D φ x j) (rem D φ x j) = H D φ y t j := by
  simp only [Algebraic.H, Algebraic.term, z, rem, H, L, hy, map_sub, map_mul, scalar_const,
    map_add, map_ofNat, map_pow]
  ring

def g : U := t * scalar φ D.q + scalar φ D.ρ * scalar φ D.M * scalar φ D.B

def i (h : U) : U := h * scalar φ D.ℓ + scalar φ D.ρ * scalar φ D.M * scalar φ D.B

theorem scaled_F (h : U) (hh : 2*h = 1) (hy : y = scalar φ D.ρ * x) (j : Fin 3) :
    Algebraic.F (scalar φ D.M) (scalar φ D.B) (scalar φ D.M + t * scalar φ D.p)
      (t * scalar φ D.E) (g D φ t) (i D φ h) (scalar φ D.ρ) x
      (z D φ x j) (rem D φ x j) = F D φ y t j := by
  simp only [Algebraic.F, Algebraic.term, g, i, z, rem, F, L, hy, map_sub, map_mul,
    scalar_const, map_add, map_ofNat, map_pow]
  linear_combination x * scalar φ D.ρ * scalar φ D.ℓ * hh

/-- Rescale the quotient before any series operations. The free variable t
tracks the degree filtration and can also be set to 1. -/
theorem total (h : U) (hh : 2*h = 1) (hx : x * scalar φ D.a₀ = 1)
    (hy : y = scalar φ D.ρ * x) :
    Algebraic.total (scalar φ D.M) (scalar φ D.B) (scalar φ D.M + t * scalar φ D.p)
      (t * scalar φ D.E) (g D φ t) (i D φ h) (scalar φ D.ρ) x (z D φ x) (rem D φ x) =
      value D φ y t := by
  simp only [Algebraic.total, scaled_H D φ y t x hy, scaled_F D φ y t x h hh hy,
    scaled_pair D φ y t x hx hy, value, delta]
  ring

/-- Full invariant-tensor identity with the three discarded factors left explicit. -/
theorem invariantTensor (h : U) (hh : 2*h = 1) (hx : x * scalar φ D.a₀ = 1)
    (hy : y = scalar φ D.ρ * x) :
    ReversalTensor.invariantTensor
      (Algebraic.scaled (scalar φ D.M) (scalar φ D.B) (scalar φ D.M + t * scalar φ D.p)
        (t * scalar φ D.E) (g D φ t) (i D φ h) h (scalar φ D.ρ)) x (z D φ x) =
      (1+x-z D φ x 0) * (1+x-z D φ x 1) * (1+x-z D φ x 2) * value D φ y t := by
  rw [Algebraic.split _ _ _ _ _ _ _ _ _ _ (rem D φ x) hh (rem_identity D φ x hx),
    total D φ y t x h hh hx hy]

end Formula
end Turns.Reversal.ProjectionMoments.Input
