import EvansCodazziDerivative

/-! Differential identities for all five row constraints. These are
checked as polynomial identities for the rational physical ODE. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans.Symbol
open Scalar

def drag (i : Fin 5) : Scalar :=
  1 + int 5 * r * inv {a := 1} +
    (if i = 4 then rat 5 2 * r * (inv {a := 1} - inv {x := 1}) else 0)

def feed0 : Scalar :=
  rat (-19) 700 * Scalar.w * (int 5*r+int 7) *
    (int 125*r^2+int 350*r+int 1176) * inv {r := 2, a := 2}

def feed1 : Scalar :=
  rat 19 28 * Scalar.w * (int 5*r+int 7) * (int 5*r+int 14) * inv {r := 1, a := 2}

def feed2 : Scalar := int 5 * inv {a := 1}

def supply (i : Fin 5) (j : Fin 20) : Scalar :=
  if i = 4 then
    feed0 * (codazzi 0 j).expr + feed1 * (codazzi 1 j).expr + feed2 * (codazzi 2 j).expr
  else 0

def codazziResidual (i : Fin 5) (j : Fin 20) : Scalar :=
  fracDot (codazzi i j) +
    Scalar.sum (fun k => (codazzi i k).expr * (evolution k j).expr) +
    drag i * (codazzi i j).expr - supply i j

def codazziLayout : Layout := ⟨2^512,48,5⟩

theorem codazzi_test : ∀ i j, (codazziResidual i j).test codazziLayout = true := by
  decide +kernel

#print axioms codazzi_test
end PC3461.Evans.Symbol
