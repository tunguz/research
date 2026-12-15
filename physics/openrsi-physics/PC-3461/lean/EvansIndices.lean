import EvansData
import EvansJunction
import Mathlib.Analysis.Real.Sqrt

/-! Frequency normalization and the ordering of rows in the Kerr matching determinant. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Evans

def w (σ : ℝ) : ℝ := σ / Real.sqrt (19/14)

def retain : Ix → Fin 20 :=
  Fin.append (Fin.castAdd 10 : Fin 10 → Fin 20)
    (fun i : Fin 5 ↦ Fin.natAdd 10 (Junction.keep i))

end PC3461.Evans
end
