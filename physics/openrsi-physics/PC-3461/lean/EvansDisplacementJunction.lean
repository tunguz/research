import EvansDisplacementData
import EvansJunction

/-! The physical gauge jets at y=1 agree with the existing determinant
matrix for arbitrary real frequency. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 16384
noncomputable section
namespace PC3461.Evans.Symbol

theorem G_one (u : ℝ) : G 1 u = Junction.gauge u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [G,disp,Fraction.zero,Fraction.val,Fraction.param,Junction.gauge] <;> ring

#print axioms G_one
end PC3461.Evans.Symbol
