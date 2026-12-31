import Turns.UnitBlocks

/-! # The infinitesimal changes of basis in the six directed rays -/

noncomputable section
namespace Turns.Binary.Gauge

open Walk

variable {R : Type*} [CommRing R]

/-- We omit one diagonal coordinate because common scalar changes act trivially. -/
def basis (k : Fin 23) (u : Ray) : Mat R :=
  Matrix.of fun i j => if Unit.encode u * 4 + i.val * 2 + j.val = k.val then 1 else 0

/-- Infinitesimal action of the 23 chosen matrix units on the 96 turn entries. -/
def tangent (x : Fin 96 → R) : Matrix (Fin 96) (Fin 23) R :=
  Matrix.of fun j k =>
    let p := Unit.a j
    let q := Unit.b j
    let B := Unit.blocks x p.1 q.1
    (basis k p.1 * B - B * basis k q.1 : Mat R) p.2 q.2

/-- The return coefficient for a walk after removing the marked turn. -/
def ret (x : Fin 96 → R) (n : ℕ) (j : Fin 96) : R :=
  ((Walk.symbol (Unit.blocks x) ^ n) (Unit.b j) (Unit.a j)).coeff (-Walk.step (Unit.a j).1)

end Turns.Binary.Gauge
