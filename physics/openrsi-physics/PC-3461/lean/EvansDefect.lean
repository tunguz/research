import EvansFieldEquation
import EvansGenericPath

/-! Defect in the radial acceleration and the principal symbol of Ricci
in the radial direction. A zero defect gives the homogeneous radial ODE. -/
open Finset
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans.Symbol

def driver (p : Domain) (E : Fin 10 → ℝ) (i j : Idx) :=
  ∑ l, (orient i j l).v.val p * E l

def principal (D B : Field ℝ) (i j : Idx) :=
  (1/2:ℝ) * (∑ a, ∑ c, B a c * (axis 4 i * axis 4 c * D a j + axis 4 a * axis 4 j * D i c -
    axis 4 i * axis 4 j * D a c - axis 4 a * axis 4 c * D i j))

def offShell (u : ℝ) (J : ℝ → Jet) (E : ℝ → Fin 10 → ℝ) :=
  ∀ y : ℝ, 0 < y → ∀ i, HasDerivAt (fun z => J z i)
    ((∑ t, coeff y u i t * J y t)/y + Fin.append (fun _ : Fin 10 => (0:ℝ))
      (fun l => y * E y l) i) y

theorem driver_symm (p : Domain) (E : Fin 10 → ℝ) (i j : Idx) :
    driver p E i j = driver p E j i := by
  simp only [driver,orient_symm i j]

#print axioms driver_symm
end PC3461.Evans.Symbol
