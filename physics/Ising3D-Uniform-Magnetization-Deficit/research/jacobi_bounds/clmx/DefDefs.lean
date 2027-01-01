import PerMean
import PerLiftDef

/-! Derivative conventions and the four-spin change of coordinates. -/
noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

def tot (f : ℝ → ℝ) (h : ℝ) := deriv f h / f h
def var0 (f : ℝ → ℝ) := deriv (deriv f) 0 / f 0
def chi (n : ℕ) := if hn : n = 0 then (0 : ℝ) else
  letI : NeZero n := ⟨hn⟩
  var0 (Z n) / (n : ℝ)^3

abbrev Quad := (Bool × Bool) × (Bool × Bool)
def coord (i : Fin 4) (v : Quad) : ℝ :=
  let a := sgn v.1.1
  let b := sgn v.1.2
  let c := sgn v.2.1
  let d := sgn v.2.2
  match i with
  | 0 => (a + b + c + d) / 2
  | 1 => (a + b - c - d) / 2
  | 2 => (c - d + a - b) / 2
  | 3 => (c - d - a + b) / 2

def gen {V : Type} (i : V × Fin 4) (σ : V → Quad) : ℝ := coord i.2 (σ i.1)

def LiftBound : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (f : V → Fin 3 → V)
    (w : V → Fin 3 → Bool) (h : ℝ), 0 < h →
    let g := bondZ (liftShift f w)
    let b := bondZ f
    0 ≤ var0 g - 2 * var0 b ∧
    h * (var0 g - 2 * var0 b) ≤ ((b h / b 0)^2 * (g h / g 0)) * (tot g h - 2 * tot b h)

end Ising3D.Per
