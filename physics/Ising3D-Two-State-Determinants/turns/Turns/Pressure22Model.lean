import Turns.PressurePackedModel

/-!
# Ternary transfer for the degree-22 residue

A lane holds 23 base-eight digits, representing the counts of configurations
with 0 through 22 occupied bonds modulo three. Digits can have either 0 or 3
for the zero residue. Adding two lanes gives digits at most six. Folding the
third bit back onto the first reduces modulo three since 4 = 1 modulo three.

Every contributing subgraph has even boundary size after each layer, so the
highest bit of the boundary mask is the parity of the remaining bits. This
halves the size of every table.
-/

namespace Turns.Pressure.Ternary
open Packed Ising3D

def low : ℕ := (2^69 - 1) / 7 * 3
def oneMask : ℕ := (2^69 - 1) / 7

def reduce (n x : ℕ) : ℕ :=
  addShift 69 n 0 (x &&& copies 70 low n) ((x >>> 2) &&& copies 70 oneMask n)

def toggle (n k x : ℕ) : ℕ := if k < n then flip 69 n k x else x

def edge (n j k x : ℕ) : ℕ :=
  reduce n (addShift 69 n 3 x (toggle n j (toggle n k x)))

def pmask (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pmask n k ^^^ (mask 69 n k ^^^ copies 70 (2^69 - 1) n)

def vertical (n x : ℕ) : ℕ :=
  let y := Packed.vertical 69 n 3 x n
  let z := y &&& pmask n n
  addShift 69 n 3 (y ^^^ z) z

def step (W Z x : ℕ) : ℕ :=
  let n := W*Z-1
  (layerBonds W Z 1 1).foldl
    (fun y e ↦ edge n e.2.1 e.2.2 y)
    (vertical n x)

def result (L W Z : ℕ) := lane 69 0 ((step W Z)^[L] 1)

def read (x j : ℕ) := x >>> (6*j) % 8 % 3

end Turns.Pressure.Ternary
