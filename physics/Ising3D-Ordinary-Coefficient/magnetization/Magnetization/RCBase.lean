import Ising.Shared.Lattice.Currents.SwitchingLemma

/-!
# Component events for integer currents

The weights, odd sources and traced simple graph are the ordinary ones in
`Ising3D`. The two currents in `mixed` may have different edge sets.
-/

namespace Magnetization.RC
open Ising3D
noncomputable section

variable {V : Type} [DecidableEq V]

def conn (A : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, G.Reachable x y

def component (i : V) (S : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ x, G.Reachable i x ↔ x ∈ S

def closed (S : Finset V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y → (x ∈ S ↔ y ∈ S)

def internal (S : Finset V) (G : SimpleGraph V) : SimpleGraph V :=
  G ⊓ SimpleGraph.fromEdgeSet {e | ∀ v ∈ e, v ∈ S}

open Classical in
def inner (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e, v ∈ S

open Classical in
def outer (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e, v ∉ S

def event (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (M : Set V)
    (P : SimpleGraph V → Prop) : ℝ :=
  ∑' n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = M ∧ P (currentGraph E n)}
    (currentWeight E J) n

def mixed (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ) (P : SimpleGraph V → Prop) : ℝ :=
  ∑' p : (E → ℕ) × (F → ℕ),
    Set.indicator {p : (E → ℕ) × (F → ℕ) | currentSources E p.1 = ∅ ∧
      currentSources F p.2 = ∅ ∧ P (currentGraph E p.1 ⊔ currentGraph F p.2)}
      (fun p => currentWeight E J p.1 * currentWeight F J p.2) p

def mixedMarked (E F : Finset (Sym2 V)) (J : Sym2 V → ℝ) (M : Set V) (P : SimpleGraph V → Prop) : ℝ :=
  ∑' p : (E → ℕ) × (F → ℕ),
    Set.indicator {p : (E → ℕ) × (F → ℕ) | currentSources E p.1 = M ∧
      currentSources F p.2 = ∅ ∧ P (currentGraph E p.1 ⊔ currentGraph F p.2)}
      (fun p => currentWeight E J p.1 * currentWeight F J p.2) p

end
end Magnetization.RC
