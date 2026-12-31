import Magnetization.TorusEdges
import Magnetization.SpinLaws
import Magnetization.TorusCovariance

/-!
# Specialization of the finite graph observables to the periodic cube

The LLQS Hamiltonian is indexed by pairs of a site and a direction.
Bonds do not repeat when the side length is at least three, so the spin
expansion with one orientation per edge gives the same probabilities.
-/

namespace Magnetization
open Ising3D SpinGraph Finset
noncomputable section

section
variable {L : ℕ} [NeZero L]

theorem torus_boltz (hL : 3 ≤ L) (K h : ℝ) (s : Finset (InfraSite L)) :
    boltz (torusEdges L) K h univ s = p2E_weight L K h s := by
  have he : edges (torusEdges L) univ = torusEdges L := by simp [edges]
  unfold boltz p2E_weight
  rw [he, torusEdges, sum_image]
  · rfl
  · intro b _ c _ hbc
    exact infra_bond_injective L hL (congrArg (fun p : InfraSite L × InfraSite L =>
      s(p.1, p.2)) hbc)

theorem torus_part (hL : 3 ≤ L) (K h : ℝ) :
    part (torusEdges L) K h univ = exAH_Z L K h := by
  rw [p2E_Z_eq_sum_weight]
  simp only [part, powerset_univ, torus_boltz hL]

end

theorem torus_mean (K h : ℝ) (N : ℕ) (i : InfraSite (2 * (N + 2))) :
    meanNum (torusEdges (2 * (N + 2))) K h univ i / part (torusEdges (2 * (N + 2))) K h univ =
      torusMag K N h := by
  have hL : 3 ≤ 2 * (N + 2) := by omega
  rw [torusMag_eq, ← field_site_mean K h i]
  simp only [meanNum, powerset_univ, torus_boltz hL, torus_part hL, p2E_gibbs]

theorem torus_pair (K h : ℝ) (N : ℕ) (i j : InfraSite (2 * (N + 2))) :
    pairNum (torusEdges (2 * (N + 2))) K h univ i j / part (torusEdges (2 * (N + 2))) K h univ -
      torusMag K N h ^ 2 = torusCov K h N (i - j) := by
  have hL : 3 ≤ 2 * (N + 2) := by omega
  rw [torusCov, ← field_pair_mean K h i j]
  simp only [pairNum, powerset_univ, torus_boltz hL, torus_part hL, p2E_gibbs]

/-- The abstract connected correlation at two sites is the covariance at their displacement. -/
theorem torus_cov (K h : ℝ) (N : ℕ) (i j : InfraSite (2 * (N + 2))) :
    cov (torusEdges (2 * (N + 2))) K h univ i j = torusCov K h N (i - j) := by
  rw [cov, mean, mean, torus_mean, torus_mean, ← sq, torus_pair]

theorem torus_cov_origin (K h : ℝ) (N : ℕ) (j : InfraSite (2 * (N + 2))) :
    cov (torusEdges (2 * (N + 2))) K h univ 0 j = torusCov K h N j := by
  rw [torus_cov, torusCov, torusCov, ← field_pair_mean K h 0 j]

theorem torus_cov_lifted (K h : ℝ) (N : ℕ) (i j : Fin 3 → ℤ) :
    cov (torusEdges (2 * (N + 2))) K h univ (infraEmbed _ i) (infraEmbed _ j) =
      liftedCov K h N (i - j) := by
  rw [torus_cov, liftedCov, infraEmbed_sub]

end
end Magnetization
