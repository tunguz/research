import Ising.Shared.Criticality.InfraredBounds.Definitions

/-! Finite spin expansions on a graph with one orientation chosen per bond.
All partition sums in this section are unnormalized. -/

namespace Magnetization.SpinGraph

open Ising3D Finset
noncomputable section

variable {V : Type} [DecidableEq V]

def edges (E : Finset (V × V)) (A : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ A ∧ e.2 ∈ A

def pair (s : Finset V) (e : V × V) := spin s e.1 * spin s e.2

def boltz (E : Finset (V × V)) (K h : ℝ) (A s : Finset V) : ℝ :=
  Real.exp (K * (∑ e ∈ edges E A, pair s e) + h * ∑ i ∈ A, spin s i)

def part (E : Finset (V × V)) (K h : ℝ) (A : Finset V) : ℝ :=
  ∑ s ∈ A.powerset, boltz E K h A s

def marg (E : Finset (V × V)) (K h : ℝ) (A T u : Finset V) : ℝ :=
  ∑ s ∈ A.powerset, if s ∩ T = u then boltz E K h A s else 0

def pairNum (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i j : V) : ℝ :=
  ∑ s ∈ A.powerset, spin s i * spin s j * boltz E K h A s

def meanNum (E : Finset (V × V)) (K h : ℝ) (A : Finset V) (i : V) : ℝ :=
  ∑ s ∈ A.powerset, spin s i * boltz E K h A s

/-- Every vertex lies in a component that meets the seed set. -/
def spans (A B : Finset V) (F : Finset (V × V)) : Prop :=
  B ⊆ A ∧ ∀ U : Finset V, U ⊆ A → B ⊆ U →
    (∀ e ∈ F, e.1 ∈ U ↔ e.2 ∈ U) → A ⊆ U

open Classical in
def clusters (E : Finset (V × V)) (A B : Finset V) : Finset (Finset (V × V)) :=
  (edges E A).powerset.filter (spans A B)

def active (K : ℝ) (s : Finset V) (F : Finset (V × V)) : ℝ :=
  ∏ e ∈ F, (Real.exp (K * pair s e) - 1)

def link (E : Finset (V × V)) (K : ℝ) (A : Finset V) (i j : V) : ℝ :=
  ∑ F ∈ clusters E A {i}, ∑ s ∈ A.powerset, spin s i * spin s j * active K s F

def ghost (E : Finset (V × V)) (K h : ℝ) (A : Finset V) : ℝ :=
  ∑ B ∈ A.powerset, ∑ F ∈ clusters E A B, ∑ s ∈ A.powerset,
    (∏ i ∈ B, (Real.exp (2 * h * spin s i) - 1)) * active (2*K) s F

theorem part_pos (E : Finset (V × V)) (K h : ℝ) (A : Finset V) : 0 < part E K h A :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset A⟩

end
end Magnetization.SpinGraph
