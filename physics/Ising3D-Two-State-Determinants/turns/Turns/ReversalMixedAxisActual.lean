import Turns.ReversalMixedAxisLog
import Turns.ReversalMixedFactors

/-!
# Specialization of the tensor to ρ = 0

The active phase is V and U is its reciprocal. Both inactive phases are
one. The argument works with arbitrary perturbations of positive degree,
without any relation among their orders.
-/
noncomputable section
namespace Turns.ReversalMixed.Axis
open PowerSeries

variable {R : Type*} [CommRing R]

section Scalar
variable (y E B l P Q V U : R)

def inactiveH := 1 + 2*(E*P)*y
def inactiveF := 1 + l*y + 2*(E*P+E*Q)*y
def activeH := 1-y*(1-V)-2*(E*P)*y + E*P*y*(1-V-2)^2*U
def activeF := 1-y*(1-V)+B*y*(1-V)+(l-2*(E*P)-2*(E*Q))*y +
  (E*P+E*Q)*y*(1-V-2)^2*U

def axisA :=
  let h := inactiveH y E P
  let f := inactiveF y E l P Q
  y*P*f^2 + 2*(h-f)*f*y*(P+Q) - 2*y^2*f

def axisC :=
  let h := inactiveH y E P
  let f := inactiveF y E l P Q
  (1-y)*f^2 + 2*(h-f)*f*(1-y+B*y+l*y) + 4*E*y^2*f

def axisD :=
  let h := inactiveH y E P
  let f := inactiveF y E l P Q
  y*(1+E*P)*f^2 + 2*(h-f)*f*y*(1-B+E*P+E*Q) - 2*E*y^2*f

def tensor :=
  let h := inactiveH y E P
  let f := inactiveF y E l P Q
  projected V 1 1 U 1 1 (activeH y E P V U) h h (activeF y E B l P Q V U) f f (E*y^2)

theorem tensor_eq (hvu : V*U = 1) :
    tensor y E B l P Q V U =
      E*axisA y E l P Q*U + axisC y E B l P Q + axisD y E B l P Q*V := by
  have hs : (1-V-2)^2*U = V+2+U := by linear_combination (V+2)*hvu
  unfold tensor axisA axisC axisD
  generalize inactiveH y E P = h
  generalize inactiveF y E l P Q = f
  dsimp only [activeH,activeF,projected,channel]
  rw [mul_assoc _ ((1-V-2)^2),hs,mul_assoc _ ((1-V-2)^2),hs]
  ring

end Scalar

section Regular
variable (E B l Q : S R)

def polyA : Polynomial (S R) :=
  axisA (Polynomial.C Y) (Polynomial.C E) (Polynomial.C l) Polynomial.X (Polynomial.C Q)

def polyC : Polynomial (S R) :=
  axisC (Polynomial.C Y) (Polynomial.C E) (Polynomial.C B) (Polynomial.C l)
    Polynomial.X (Polynomial.C Q)

def polyD : Polynomial (S R) :=
  axisD (Polynomial.C Y) (Polynomial.C E) (Polynomial.C B) (Polynomial.C l)
    Polynomial.X (Polynomial.C Q)

theorem axis_seed (he : constantCoeff E = 0) (hl : constantCoeff l = 0) :
    initial (polyC E B l Q) = initial seedC ∧ initial (polyA E l Q) = initial seedA := by
  simp [initial,polyC,polyA,axisC,axisA,inactiveH,inactiveF,
    Polynomial.map_sub,seedC,seedA,Y,tau,he,hl]
  rw [map_ofNat,Polynomial.C_ofNat]; ring

def solution (z : R⟦X⟧ × S R) :=
  let p := lift z.1
  E * axisD Y E B l p Q * z.2^2 + axisC Y E B l p Q * z.2 + axisA Y E l p Q = 0

theorem solution_iff (z : R⟦X⟧ × S R) :
    solution E B l Q z ↔ equation E (polyD E B l Q) (polyC E B l Q) (polyA E l Q) z := by
  simp [solution,equation,polyD,polyC,polyA,axisD,axisC,axisA,inactiveH,inactiveF]

theorem solve_tensor (he : constantCoeff E = 0) (hl : constantCoeff l = 0) :
    ∃! z, solution E B l Q z := by
  obtain ⟨hc,ha⟩ := axis_seed E B l Q he hl
  simp_rw [solution_iff]
  exact solve_axis _ _ _ _ he hc ha

theorem tensor_initial (he : constantCoeff E = 0) (hl : constantCoeff l = 0)
    {z : R⟦X⟧ × S R} (h : solution E B l Q z) :
    constantCoeff z.1 = 2 ∧ constantCoeff z.2 = -2*(1+X) := by
  obtain ⟨hc,ha⟩ := axis_seed E B l Q he hl
  exact initial_solution he hc ha ((solution_iff ..).mp h)

theorem tensor_factor {z : R⟦X⟧ × S R} (h : solution E B l Q z)
    (V U : S R) (hvu : V*U = 1) :
    let p := lift z.1
    let d := axisD Y E B l p Q
    tensor Y E B l p Q V U =
      (axisC Y E B l p Q + d*(E*z.2) + d*V) * (1-(E*z.2)*U) := by
  dsimp only
  rw [tensor_eq _ _ _ _ _ _ _ _ hvu]
  exact factor _ _ _ _ _ _ _ h hvu

end Regular
end Turns.ReversalMixed.Axis
