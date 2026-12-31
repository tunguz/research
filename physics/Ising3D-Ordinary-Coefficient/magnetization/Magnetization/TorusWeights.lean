import Magnetization.EdgeWeights
import Ising.PaperII.Moments.Tori.Partition

/-! Specialization of cut weights to the LLQS periodic cubic lattice. -/

open Ising3D

noncomputable section
namespace Magnetization

/-- Pair factor from the positive-direction torus bonds. The product handles
all parallel bonds, including the small periodic boxes. -/
def torusPair (L : ℕ) [NeZero L] (K : ℝ) : InfraSite L → InfraSite L → ℝ :=
  edgePair (fun b : InfraSite L × Fin 3 ↦ (b.1, b.1 + infraUnit L b.2)) (Real.exp (-2 * K))

theorem torusPair_symm (L : ℕ) [NeZero L] (K : ℝ) (i j : InfraSite L) :
    torusPair L K i j = torusPair L K j i :=
  edgePair_symm _ _ _ _

theorem torusPair_bounds (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (i j : InfraSite L) :
    0 < torusPair L K i j ∧ torusPair L K i j ≤ 1 :=
  edgePair_bounds _ (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) _ _

/-- LLQS's exponent is half the number of crossing bonds. -/
theorem cutWeight_torusPair (L : ℕ) [NeZero L] (K : ℝ) (S : Finset (InfraSite L)) :
    cutWeight (torusPair L K) Finset.univ S =
      exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) := by
  have hc : ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card =
      2 * (3 * S.card - (exAH_torusBonds L S).card) := by
    have h := exAH_cut_card L S
    omega
  rw [torusPair, cutWeight_edgePair, hc, pow_mul, exAE_y, sq, ← Real.exp_add,
    show -2 * K + -2 * K = -4 * K by ring]

end Magnetization
