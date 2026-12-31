import Turns.ReversalMixedChart
import Turns.ReversalMixedSamples
import Turns.ReversalProjectionRowMatch
import Turns.ReversalProjectionTaylor

/-!
# Principal coefficients for the mixed branch

Apply the grouped test at infinity to the integral Euler derivatives.
For the pole at one, the first two coefficients at infinity are a₁ and
2a₁−2a₂, with aᵢ the principal logarithm coefficients in 1−Y. Changing
the local parameter to Y−1 negates the first coefficient. For the moving
pole the first coefficient must be multiplied by 1+B to obtain a₁.
-/

noncomputable section
namespace Turns.ReversalMixed.Match
open Reversal.Poles Projection Decay.PoleGroup PowerSeries

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

def g₁ : Decay.PoleGroup (integers K) :=
  ofResidue residue unit_lift (one_ne_zero : (1 : ClosedResidue K) ≠ 0)

variable {K}

def g₂ (B : integers K) (hb : 1+residue B ≠ 0) : Decay.PoleGroup (integers K) :=
  ofResidue residue unit_lift hb

private theorem half_exists (h₃ : ‖(3:K)‖ < 1) : ∃ a : integers K, 2*a = 1 := by
  let _ := residue_char h₃
  apply IsUnit.exists_right_inv
  apply unit_lift
  rw [map_ofNat]
  exact (show ((2:ℕ) : ClosedResidue K) ≠ 0 by
    rw [Ne,CharP.cast_eq_zero_iff]
    decide)

def half (h₃ : ‖(3:K)‖ < 1) := (half_exists h₃).choose

theorem half_eq (h₃ : ‖(3:K)‖ < 1) : 2 * half h₃ = 1 := (half_exists h₃).choose_spec

def l₁ (f : PowerSeries (integers K)) : integers K :=
  -coeff 1 ((g₁ K).test f)

def l₂ (h₃ : ‖(3:K)‖ < 1) (f : PowerSeries (integers K)) : integers K :=
  coeff 1 ((g₁ K).test f) - half h₃ * coeff 2 ((g₁ K).test f)

def d (B : integers K) (hb : 1+residue B ≠ 0) (f : PowerSeries (integers K)) : integers K :=
  4*(1+B)*coeff 1 ((g₂ B hb).test f)

variable (K) [CharZero K]

open Classical in
def readings (h₃ : ‖(3:K)‖ < 1) : Implicit.Readings (integers K) where
  first i x y z := l₁ (Mixed.liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x)
    1 (i.1+1,i.2.2,i.2.1))
  second i x y z := l₂ h₃ (Mixed.liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x)
    1 (i.1+1,i.2.2,i.2.1))
  moving i x y z := if hb : 1+residue (1+z) ≠ 0 then
    d (1+z) hb (Mixed.liftRow (integers K).subtype 1 (1+z) (2+y) 1 (1+x)
      2 (i.1+2,i.2.2,i.2.1)) else 0

end Turns.ReversalMixed.Match
