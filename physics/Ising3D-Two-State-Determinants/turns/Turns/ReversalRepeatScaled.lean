import Turns.ReversalPolesCases

/-! # Output of the secondary scaling at a double root -/
namespace Turns.Reversal.Poles

open Walk

structure RepeatScaled (Q : ℚ) (K : Type*) [NormedField K] [CharZero K] [IsUltrametricDist K] where
  U : Mat K
  V : Mat K
  W : Mat K
  s : K
  ρ : integers K
  M : integers K
  B : integers K
  D : integers K
  E : integers K
  G : integers K
  I : integers K
  y : K
  rows : Rows Q s U V W
  ne : s ≠ 0
  small : ‖s‖ < 1
  diff : U.trace - W.trace = 2
  det : (U-W).det = 1
  rho_ne : (ρ : K) ≠ 0
  rho_small : residue ρ = 0
  a : U.trace - 1 = (ρ : K) * M
  b : V.trace = (ρ : K) * B
  d : U.det = (ρ : K) * D
  e : V.det = (ρ : K)^2 * E
  g : (U*V).trace = (ρ : K) * G
  i : (V*W).trace = (ρ : K) * I
  y_eq : y = s^2 / (ρ : K)
  y_small : ‖y‖ < 1
  d_eq : residue D = residue M
  e_eq : residue E = 0
  g_eq : residue G = 0
  i_eq : residue I = 0
  unit : residue M ≠ 0 ∨ residue B ≠ 0

end Turns.Reversal.Poles
