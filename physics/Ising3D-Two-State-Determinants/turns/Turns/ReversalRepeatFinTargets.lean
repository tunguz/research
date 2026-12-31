import Turns.ReversalFiniteEncode
import Turns.ReversalRepeatFinLinkBase

/-!
# Packed secondary targets

The original packing reserves positions 6 and 7 for auxiliary variables.
Specialization at one strips their powers after checking the homogeneous
products. The difference target uses 11 = 9 + 2 and ternary Frobenius.
-/

noncomputable section
namespace Turns.Reversal.Poles.Secondary
open MvPolynomial

def φ : Poly →+* Poly := eval₂Hom C ![X 0,X 1,X 6,X 3,X 4,X 2,1,1]

def targetE : Conv.Equation :=
  ⟨0,[Conv.atom 0 0 false true],[Conv.atom 0 (1089*6) false false]⟩

def targetG : Conv.Equation :=
  ⟨0,[Conv.atom 0 0 false true],[Conv.atom 11 0 false false]⟩

def targetD : Conv.Equation :=
  ⟨0,[Conv.atom 0 0 false true],
    [Conv.atom (17*11) 0 false false,
     Conv.atom (17*10) 33 false false,
     Conv.atom (17*9) (33*2) false false,
     Conv.atom (17*2) (33*9) true false,
     Conv.atom 17 (33*10) true false,
     Conv.atom 0 (33*11) true false]⟩

def targetPlus : Conv.Equation :=
  ⟨0,[Conv.atom 0 0 false true],[Conv.atom (289*15) 0 false false]⟩

def targetMinus : Conv.Equation :=
  ⟨0,[Conv.atom 0 0 false true],[Conv.atom (289*14) 0 false false]⟩

theorem φ_X (i : Fin 8) : φ (X i) = ![X 0,X 1,X 6,X 3,X 4,X 2,1,1] i :=
  eval₂Hom_X' _ _ _

private theorem term (w k i : ℕ) (minus neg : Bool) (hi : i < 18513) :
    φ (Conv.ep w (Conv.atom k i minus neg)) =
    (if minus = neg then (1:Poly) else -1) * X 0 ^ (k%17) *
      X 1 ^ (k/17%17) * X 6 ^ (k/289%17) * X 3 ^ (i%33) *
      X 4 ^ (i/33%33) * X 2 ^ (i/1089) := by
  rw [Conv.atom_value _ _ _ _ _ hi,Conv.mono]
  split <;> simp [φ_X,mul_assoc]

theorem targetE_value : -(φ (targetE.left * targetE.right)) = X 2 ^ 6 := by
  simp (disch := decide) [targetE, Conv.Equation.left, Conv.Equation.right, Conv.evaluate, term]

theorem targetG_value : -(φ (targetG.left * targetG.right)) = X 0 ^ 11 := by
  simp (disch := decide) [targetG, Conv.Equation.left, Conv.Equation.right, Conv.evaluate, term]

theorem targetPlus_value : -(φ (targetPlus.left * targetPlus.right)) = X 6 ^ 15 := by
  simp (disch := decide) [targetPlus, Conv.Equation.left, Conv.Equation.right, Conv.evaluate, term]

theorem targetMinus_value : -(φ (targetMinus.left * targetMinus.right)) = X 6 ^ 14 := by
  simp (disch := decide) [targetMinus, Conv.Equation.left, Conv.Equation.right, Conv.evaluate, term]

theorem targetD_value : -(φ (targetD.left * targetD.right)) = (X 1-X 4) ^ 11 := by
  have hsq (x y : Poly) : (x-y)^2 = x^2 + x*y + y^2 := by
    have h₃ : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
    linear_combination -(x*y)*h₃
  have hf (x y : Poly) : (x-y)^11 = (x^9-y^9)*(x^2 + x*y + y^2) := by
    rw [show 11 = 9+2 by decide,pow_add,hsq,show 9 = 3*3 by decide,
      pow_mul,sub_pow_char,sub_pow_char,pow_mul,pow_mul]
  rw [hf]
  simp (disch := decide) [targetD, Conv.Equation.left, Conv.Equation.right, Conv.evaluate, term]
  ring

end Turns.Reversal.Poles.Secondary
