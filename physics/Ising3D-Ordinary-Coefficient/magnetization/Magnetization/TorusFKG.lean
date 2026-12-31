import Magnetization.TorusCovariance
import Ising.Shared.Lattice.SiteFields.FKG

/-!
# Positive association on the periodic cube

The site-field formulation sums over ordered pairs. Assign the coupling
`K` only to the three positive directions from each vertex, with multiplicity.
This reproduces the torus Hamiltonian, so the finite site-field FKG theorem
applies at every real external field.
-/

namespace Magnetization
open Ising3D Finset
noncomputable section

section
variable {L : ℕ} [NeZero L]

private def forwardCoupling (K : ℝ) (x y : InfraSite L) : ℝ :=
  ∑ i : Fin 3, if y = x + infraUnit L i then K else 0

omit [NeZero L] in
private theorem forwardCoupling_nonneg {K : ℝ} (hK : 0 ≤ K) (x y : InfraSite L) :
    0 ≤ forwardCoupling K x y :=
  sum_nonneg fun _ _ => ite_nonneg hK le_rfl

private theorem siteField_weight_torus (K h : ℝ) (S : Finset (InfraSite L)) :
    siteField_weight univ (forwardCoupling K) (fun _ => h) S = p2E_weight L K h S := by
  unfold siteField_weight siteField_energy p2E_weight
  rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  congr 2
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [forwardCoupling, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

private theorem siteField_gibbs_torus (K h : ℝ) (A : Finset (InfraSite L) → ℝ) :
    siteField_gibbs univ (forwardCoupling K) (fun _ => h) A = p2E_gibbs L K h A := by
  unfold siteField_gibbs siteField_sum siteField_partition p2E_gibbs
  rw [p2E_Z_eq_sum_weight]
  simp only [powerset_univ, siteField_weight_torus]

/-- The FKG inequality for the weighted spin expectations used on the torus. -/
theorem torus_fkg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) {f g : Finset (InfraSite L) → ℝ}
    (hf : siteField_increasing univ f) (hg : siteField_increasing univ g) :
    p2E_gibbs L K h f * p2E_gibbs L K h g ≤ p2E_gibbs L K h (fun S => f S * g S) := by
  simpa only [siteField_gibbs_torus] using
    siteField_fkg univ (forwardCoupling K) (forwardCoupling_nonneg hK) (fun _ => h) hf hg

end

/-- On the torus every displacement has nonnegative connected correlation. -/
theorem torusCov_nonneg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) (N : ℕ) (x : InfraSite (2 * (N+2))) :
    0 ≤ torusCov K h N x := by
  have hp := torus_fkg hK h (siteField_increasing_spin univ 0) (siteField_increasing_spin univ x)
  rw [field_site_mean, field_site_mean] at hp
  rw [torusCov, torusMag_eq, sq, sub_nonneg]
  exact hp

theorem liftedCov_nonneg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) (N : ℕ) (d : Fin 3 → ℤ) :
    0 ≤ liftedCov K h N d :=
  torusCov_nonneg hK h N (infraEmbed _ d)

end
end Magnetization
