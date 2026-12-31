import Turns.ReversalNormLift
import Turns.ReversalWalkTensorMap
import Mathlib.Algebra.CharP.Algebra

/-!
# The seven reduced tensors

Verify the chosen positive-complement lifts as ring identities in
characteristic three. All axis variables and the step variable are formal.
-/
noncomputable section
namespace Turns.ReversalNorm
open ReversalTensor

variable {R : Type*} [CommRing R]

def point (j : Fin 7) : Fin 8 → R :=
  ![![0,0,1,0,0,0,1,0], ![0,0,1,0,0,0,2,0], ![2,0,1,1,1,1,1,1],
    ![0,1,1,0,0,0,2,1], ![0,2,1,0,2,2,2,0], ![2,2,1,2,2,0,0,0],
    ![1,2,1,0,2,1,1,0]] j

def listed (j : Fin 7) (n : ℕ) (Z : Fin 3 → R) : R :=
  ((row j.val n).map (fun ⟨a,b,c,v⟩ => (v:R) * (Z 0)^a * (Z 1)^b * (Z 2)^c)).sum

def candidate (j : Fin 7) (t : R) (Z : Fin 3 → R) : R :=
  1 - ∑ n ∈ Finset.range 13, listed j n Z * t^n

variable [CharP R 3]

set_option maxHeartbeats 16000000 in
theorem tensor_eq (j : Fin 7) (t : R) (Z : Fin 3 → R) :
    invariantTensor (restore (point j)) (t^2) (fun i => t * Z i) = candidate j t Z := by
  fin_cases j <;>
  norm_num [invariantTensor, tensor, F, H, factor, diff, xi, beta, alpha, restore,
    point, omega, delta, candidate, Finset.sum_range_succ, listed, row] <;>
  grind

end Turns.ReversalNorm
