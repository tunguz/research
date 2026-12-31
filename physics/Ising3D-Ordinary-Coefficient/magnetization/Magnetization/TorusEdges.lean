import Ising.Shared.Criticality.InfraredBounds.Definitions

/-! The positive coordinate directions index the bonds used by the torus Hamiltonian. -/

namespace Magnetization
open Ising3D Finset
noncomputable section

def torusEdges (L : ℕ) [NeZero L] : Finset (InfraSite L × InfraSite L) :=
  univ.image (fun b : InfraSite L × Fin 3 => (b.1, b.1 + infraUnit L b.2))

theorem mem_torusEdges {L : ℕ} [NeZero L] {x y : InfraSite L} :
    (x, y) ∈ torusEdges L ↔ ∃ i, y = x + infraUnit L i := by
  simp [torusEdges, eq_comm]

end
end Magnetization
