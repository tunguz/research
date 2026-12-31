import Magnetization.RCLong
import Magnetization.RCCoefficient
import Magnetization.RCExchange

/-!
# Random-current formulas on the cubic torus

The origin is the first mark. The volume index `N` gives side length
`2 * (N + 2)`, covering every even side length at least four.
-/

namespace Magnetization.RC
open Ising3D Finset SpinGraph

variable {K h : ℝ}

theorem torus_ghost (hK : 0 ≤ K) (hh : 0 ≤ h) (N : ℕ) (i : InfraSite (2 * (N + 2))) :
    currentSum (bonds (torusEdges (2 * (N + 2))) (full univ)) (J K h) (marks (some i) none) /
      Z (torusEdges (2 * (N + 2))) K h (full univ) = torusMag K N h :=
  (mean_ratio _ (torus_oriented (by omega)) hK hh univ i (mem_univ _)).trans (torus_mean K h N i)

theorem torus_mass_bound (hK : 0 ≤ K) (hh : 0 ≤ h) (N : ℕ) :
    h * (∑ T ∈ (univ : Finset (InfraSite (2 * (N + 2)))).powerset, ∑ j ∈ T,
      w (torusEdges (2 * (N + 2))) K h univ T 0 j) ≤ torusMag K N h :=
  (mass_bound _ (torus_oriented (by omega)) hK hh univ 0 (mem_univ _)).trans_eq
    (torus_mean K h N 0)

theorem torus_covariance (hK : 0 ≤ K) (hh : 0 ≤ h) (N : ℕ) (j : InfraSite (2 * (N + 2))) :
    torusCov K h N j = ∑ T ∈ (univ : Finset (InfraSite (2 * (N + 2)))).powerset,
      w (torusEdges (2 * (N + 2))) K h univ T 0 j *
        D (torusEdges (2 * (N + 2))) K h univ T :=
  (torus_cov_origin K h N j).symm.trans
    (covariance _ (torus_oriented (by omega)) hK hh univ 0 j (mem_univ _) (mem_univ _))

/-- Equation (chi), with the susceptibility expressed as the field derivative. -/
theorem torus_chi (hK : 0 ≤ K) (hh : 0 ≤ h) (N : ℕ) :
    (∀ j, 0 ≤ torusCov K h N j) ∧ h * deriv (torusMag K N) h ≤ torusMag K N h ∧
      torusMag K N h ≤ 1 := by
  have he := chi (torusEdges (2 * (N + 2))) (torus_oriented (by omega))
    hK hh univ 0 (mem_univ _)
  rw [torusSusceptibility_eq_sum]
  simpa only [mem_univ, forall_const, torus_cov_origin, mean, torus_mean] using he

end Magnetization.RC
