import Turns.ReversalNormCalcData

/-! # Packed evaluation of the positive logarithmic derivative -/

namespace Turns.ReversalNorm

/-- Spatial coordinates use offsets ±1, ±667 and ±702 relative to 702 for
each step. We only read the digit at the center. -/
def bit (b i : ℕ) : ℕ := 1 <<< (b * i)

def term (b m : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  let (a, c, d, v) := e
  v * (bit b 703 + bit b 701)^a * (bit b 1369 + bit b 35)^c *
    (bit b 1404 + bit b 0)^d * (bit b 703 * bit b 701)^((m-(a+c+d))/2)

/-- Evaluate the coefficient of degree m in the subtracted polynomial. -/
def input (j : Fin 7) (b m : ℕ) : ℕ := ((row j.val m).map (term b m)).sum

/-- Sliding window for n Q_n + ∑ Q_i G_(n-i). The second index is the
lag from the current position. Values below zero are read as zero. -/
def tab (P : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 => fun k =>
    let g := tab P n
    if k = 0 then (n+1) * P (n+1) + ((List.range 12).map fun i => P (i+1)*g i).sum
    else g (k-1)

def width (j : Fin 7) : ℕ := match j.val with
  | 0 => 93
  | 1 => 77
  | 2 => 275
  | 3 => 155
  | 4 => 150
  | 5 => 278
  | _ => 230

def packedGhost (j : Fin 7) (n : ℕ) : ℕ :=
  if n%2 = 1 then 0 else (tab (input j (width j)) n 0 >>> (width j * (702 * n))) % (2 ^ width j)

def Passes (j : Fin 7) : Prop :=
  ∀ n : Fin 73, ghostTable j n = -(packedGhost j n : ℤ)
instance (j : Fin 7) : Decidable (Passes j) := by unfold Passes; infer_instance

end Turns.ReversalNorm
