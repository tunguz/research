import PerLift

/-! Couplings on the disagreement and agreement sets. Each sum includes
the spins outside its active set, which will contribute a fixed multiplier. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit FiniteSpin
open private coverTerm from PerLift

variable {V : Type} [Fintype V] [DecidableEq V]

def disK (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (d : V → Bool) :
    (V × Fin 3) ⊕ V → ℝ
  | .inl (x,i) => if d x && d (f x i) then
        (if w x i then -(2 * criticalBeta) else 2 * criticalBeta) else 0
  | .inr _ => 0

def agrK (f : V → Fin 3 → V) (h : ℝ) (d : V → Bool) :
    (V × Fin 3) ⊕ V → ℝ
  | .inl (x,i) => if !(d x) && !(d (f x i)) then 2 * criticalBeta else 0
  | .inr x => if d x then 0 else 2 * h

def sectorZ (f : V → Fin 3 → V) (k : (V × Fin 3) ⊕ V → ℝ) :=
  numerator Finset.univ (coverTerm f) k 0

theorem sectorZ_pos (f : V → Fin 3 → V) (k : (V × Fin 3) ⊕ V → ℝ) :
    0 < sectorZ f k := partition_pos _ _ _

def jointZ (f : V → Fin 3 → V) (w : V → Fin 3 → Bool) (h : ℝ) (d : V → Bool) :=
  sectorZ f (disK f w d) * sectorZ f (agrK f h d)

end Ising3D.Per
