import Turns.PressurePacked
import Ising.Shared.Lattice.Coefficients.CoeffModelDefs

/-!
# Word-parallel transfer for the even-subgraph sum

The packed integer holds the low `w` bits of every mask entry. Multiplying
a configuration by the bond weight `2^b` now costs a binary shift.
-/

namespace Turns.Pressure.Packed

open Ising3D

def vertical (w n b x : ℕ) : ℕ → ℕ
  | 0 => x
  | i + 1 => weigh w n b i (vertical w n b x i)

def step (w b W Z x : ℕ) : ℕ :=
  (layerBonds W Z (2^b) (2^b)).foldl
    (fun y e ↦ bond w (W*Z) b e.2.1 e.2.2 y)
    (vertical w (W*Z) b x (W*Z))

def evaluate (w b L W Z : ℕ) : ℕ :=
  lane w 0 ((step w b W Z)^[L] 1)

end Turns.Pressure.Packed
