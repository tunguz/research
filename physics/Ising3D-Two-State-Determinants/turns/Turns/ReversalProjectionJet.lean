import Turns.ReversalProjectionInitial
import Turns.ReversalProjectionMomentsBridge
import Turns.ReversalMixedInitial

/-!
# The first two active coefficients at the origin

In the quotient before forming the logarithm, replace each t/V by a
new variable u. Active axes specialize to V = 0, inactive axes to V = 1
and u = 0. This extracts the terms saturating the negative-degree bound.
-/
noncomputable section
namespace Turns.Projection.Jet
open scoped PowerSeries Polynomial
open Polynomial Turns.Decay.PoleGroup

variable {R : Type*} [CommRing R]

/-- Polynomial extension of R on t = vᵢuᵢ. The specializations ℓ, ρ and a₀
are zero. No division by a phase occurs here. -/
def scaled (M B P E Q y t : R) (v u : Fin 3 → R) : R :=
  let h := fun j => 1-M*y*(1-v j) + P*y*((1+v j)^2*u j - 2*t)
  let f := fun j => 1-(M-B)*y*(1-v j) + (P+Q)*y*((1+v j)^2*u j - 2*t)
  let d := fun j k n => (h j-f j)*f k*f n - E*y^2*(v j*u k+v k*u j-2*t)*f n
  f 0 * f 1 * f 2 + d 0 1 2 + d 1 2 0 + d 2 0 1

def r₀ (M B y : R) := (1-(M-B)*y)*(1-(M+B)*y)
def r₁ (M B P E Q y : R) := y*P*(1-M*y) - Q*B*y^2 - E*y^2*(1-(M-B)*y)
def r₂ (P E Q y : R) := y^2*(P^2-Q^2)-2*E*y^3*(P+Q)

theorem one_axis (M B P E Q y u : R) :
    scaled M B P E Q y 0 ![0,1,1] ![u,0,0] =
      (1-M*y) + (y*P - 2*E*y^2)*u := by
  simp [scaled]
  ring

theorem two_axes (M B P E Q y u v : R) :
    scaled M B P E Q y 0 ![0,0,1] ![u,v,0] =
      r₀ M B y + r₁ M B P E Q y*(u+v) + r₂ P E Q y*u*v := by
  simp [scaled,r₀,r₁,r₂]
  ring


variable {k : Type*} [Field k]

theorem units (M : k) : IsUnit (↑(factor M) : k⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_coe]
  simp [factor]

/-- The one-active coefficient is minus the first logarithmic
derivative. The two-active one is the mixed logarithmic derivative.
Use the polynomial identity for its numerator before reducing at three. -/
theorem solutions (M B P E Q : k) :
    ∃ f g : k⟦X⟧,
      f * ↑(factor M) = (↑(-(X*C P - C (2*E)*X^2) : k[X]) : k⟦X⟧) ∧
      g * ↑((factor (M-B)*factor (M+B))^2 : k[X]) =
        (↑(-X^2 * numerator M B P E Q ^2 : k[X]) : k⟦X⟧) := by
  obtain ⟨u,hu⟩ := (units M).exists_right_inv
  obtain ⟨v,hv⟩ := ((units (M-B)).mul (units (M+B))).exists_right_inv
  let d := r₀ (C M) (C B) X
  let a := r₁ (C M) (C B) (C P) (C E) (C Q) X
  let b := r₂ (C P) (C E) (C Q) X
  refine ⟨(↑(-(X*C P - C (2*E)*X^2) : k[X]) : k⟦X⟧)*u,
    (↑(b*d - a^2 : k[X]) : k⟦X⟧)*v^2,?_,?_⟩
  · rw [mul_assoc,mul_comm u,hu,mul_one]
  · rw [coe_pow,coe_mul,mul_assoc,mul_comm (v^2), ← mul_pow,hv,one_pow,mul_one]
    apply coe_inj.mpr
    have he := ReversalMixed.mixed_square (C M) (C B) X (C P) (C E) (C Q)
    dsimp only [a,b,d,r₀,r₁,r₂,numerator,factor]
    rw [map_sub,map_mul]
    convert he using 1
    ring

open Turns.Reversal.ProjectionMoments Input.Formula

variable {U : Type*} [CommRing U]

/-- The extension agrees exactly with the tensor as a polynomial
identity under the Laurent substitution. -/
theorem bridge (D : Input R) (φ : Phases R →+* U) (y t : U)
    (ha : scalar φ D.a₀ = 0) (hr : scalar φ D.ρ = 0) (hl : scalar φ D.ℓ = 0) :
    value D φ y t = scaled (scalar φ D.M) (scalar φ D.B) (scalar φ D.p)
      (scalar φ D.E) (scalar φ D.q) y t (fun j => φ (V j)) (fun j => t*φ (W j)) := by
  have hh (j : Fin 3) : H D φ y t j =
      1 - scalar φ D.M*y*(1-φ (V j)) +
      scalar φ D.p*y*((1+φ (V j))^2*(t*φ (W j))-2*t) := by
    simp only [H,L,Input.S,Input.w,map_mul,map_sub,map_add,map_pow,scalar_const,
      map_ofNat,map_one,ha,hr]
    ring
  have hf (j : Fin 3) : F D φ y t j =
      1 - (scalar φ D.M-scalar φ D.B)*y*(1-φ (V j)) +
      (scalar φ D.p+scalar φ D.q)*y*((1+φ (V j))^2*(t*φ (W j))-2*t) := by
    simp only [F,L,Input.S,Input.w,map_mul,map_sub,map_add,map_pow,scalar_const,
      map_ofNat,map_one,ha,hr,hl]
    ring
  have hp (j l : Fin 3) : pairTerm D φ y t j l =
      scalar φ D.E*y^2*(φ (V j)*(t*φ (W l))+φ (V l)*(t*φ (W j))-2*t) := by
    simp only [pairTerm,D.pair_identity,map_mul,map_sub,map_add,map_pow,scalar_const,
      map_one,ha]
    ring
  simp only [value,delta,hh,hf,hp,scaled]

end Turns.Projection.Jet
