import PerBase

/-! A three-direction periodic Ising model and a binary cover of its bonds. -/

noncomputable section
namespace Ising3D.Per
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS

variable {V : Type} [Fintype V] [DecidableEq V]

def bondZ (shift : V → Fin 3 → V) (h : ℝ) : ℝ :=
  ∑ σ : V → Bool, Real.exp ((∑ x, ∑ i, criticalBeta * sgn (σ x) * sgn (σ (shift x i))) +
    ∑ x, h * sgn (σ x))

def liftShift (shift : V → Fin 3 → V) (twist : V → Fin 3 → Bool)
    (p : V × Bool) (i : Fin 3) : V × Bool :=
  (shift p.1 i, Bool.xor p.2 (twist p.1 i))

end Ising3D.Per
