import Turns.ReversalMixedAxisThirdLift
import Turns.ReversalMixedAxisThirdValue

/-!
# Exact masked cubic specialization of the graded tensor

Both the thermal series and the perturbation series are retained. In the
constant coefficient in all other small parameters, the crossed terms drop
out and the fully saturated tensor is cubic in the perturbation variable.
-/
noncomputable section
namespace Turns.ReversalMixed.Third
open PowerSeries Reversal.ProjectionMoments Pole.Explicit Turns.RepeatDegree
open Projection.Jet

variable {R : Type*} [CommRing R]

namespace Mask

variable (m : Mask)

def s₁ (R : Type*) [CommRing R] := m.slope R 0 + m.slope R 1 + m.slope R 2
def s₂ (R : Type*) [CommRing R] :=
  m.slope R 0*m.slope R 1 + m.slope R 0*m.slope R 2 + m.slope R 1*m.slope R 2
def s₃ (R : Type*) [CommRing R] := m.slope R 0*m.slope R 1*m.slope R 2

/-- Keep the one-, two- and three-axis terms separate. -/
def series (d a b c : R) : R⟦X⟧ :=
  C d + C (m.s₁ R*a)*X + C (m.s₂ R*b)*X^2 + C (m.s₃ R*c)*X^3

set_option maxHeartbeats 800000 in
theorem cubic (M B P E t y z : R) :
    let u := 1-(M-B)*y
    let v := 1-M*y
    let g := (1+t)*y
    scaled M B P E (P*t) y 0 (m.point R) (fun i => m.slope R i*z) =
    u^2*(1-(M+2*B)*y) +
    m.s₁ R*(P*(u^2*y+2*u*(v-u)*g))*z +
    m.s₂ R*(P^2*(2*u*y*g+(v-2*u)*g^2))*z^2 +
    m.s₃ R*(P^3*(3*y*g^2-2*g^3))*z^3 := by
  dsimp only [scaled, point,s₁,s₂,s₃]
  simp only [sub_zero,add_zero,one_pow,one_mul,zero_mul,mul_zero,mul_one]
  ring

theorem map_slope (j : Fin 3) :
    (C (m.slope R j) : R⟦X⟧) = m.slope R⟦X⟧ j := by
  fin_cases j <;> simp [slope,apply_ite (C (R := R))]

theorem series_eq (M B P E t : R) :
    scaled (C (C M)) (C (C B)) (C (C P)) (C (C E)) (C (C (P*t))) (C X) 0
      (m.point R⟦X⟧⟦X⟧) (fun i => m.slope R⟦X⟧⟦X⟧ i * X) =
    m.series (r M B) (C P*A M B t) (C P^2*D M B t) (C P^3*N t) := by
  rw [map_mul C P t,map_mul,m.cubic]
  simp only [series,r,A,D,N,h,f,K,g,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,
    s₁,s₂,s₃,map_slope]

variable [Algebra ℚ R] (M B P E t : R)

def logarithm :=
  transpose R (m.push (Scale.cc R) (logOf (Pole.graded (family M B 0 0 P E (P*t)))))

theorem derivative :
    d⁄dX (m.logarithm M B P E t) *
        m.series (r M B) (C P*A M B t) (C P^2*D M B t) (C P^3*N t) =
      d⁄dX (m.series (r M B) (C P*A M B t) (C P^2*D M B t) (C P^3*N t)) := by
  let ψ := (Scale.cc R).comp (constantCoeff (R := Pole.Explicit.A R))
  let Δ := family M B 0 0 P E (P*t)
  have h : transpose R (m.push ψ Δ.quotient) =
      m.series (r M B) (C P*A M B t) (C P^2*D M B t) (C P^3*N t) := by
    rw [m.transpose_scaled ψ Δ,← m.series_eq M B P E t]
    all_goals simp [ψ,Δ,family,val,Scale.cc]
  rw [logarithm,m.lift_log,m.push_log ψ Δ.quotient_good Δ.quotient_constant,← h]
  exact Face.transpose_derivative _ (m.push_constant ψ Δ.quotient_constant)

end Mask
end Turns.ReversalMixed.Third
