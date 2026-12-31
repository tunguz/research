import Magnetization.SpinGraph

/-! Normalizations for the component expansion. -/

namespace Magnetization.SpinGraph
open Ising3D Finset
noncomputable section
variable {V : Type} [DecidableEq V]

def law (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) : ℝ :=
  marg E K h A T u / part E K h A

def mean (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i : V) : ℝ :=
  meanNum E K h A i / part E K h A

def cov (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i j : V) : ℝ :=
  pairNum E K h A i j / part E K h A - mean E K h A i * mean E K h A j

def miss (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) : ℝ :=
  (∑ S ∈ (A \ T).powerset, ghost E K h S * part E K 0 (A \ S) *
    part E K 0 ((A \ T) \ S)) / (part E K h A * part E K h (A \ T))

def mass (E : Finset (V × V)) (K h : ℝ) (A T : Finset V) (i j : V) : ℝ :=
  link E K T i j * part E K h (A \ T) / part E K h A

end
end Magnetization.SpinGraph
