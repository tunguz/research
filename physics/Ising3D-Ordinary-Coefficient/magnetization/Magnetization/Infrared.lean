import Magnetization.TranslatedFlow
import Magnetization.FlowOverlap
import Magnetization.UnitFlow
import Magnetization.FieldEnergy
import Magnetization.TorusCovariance

/-!
# Infrared estimate on dyadic tori

We superpose the LLQS unit flows from the marked sites. Their pairwise
energy overlap satisfies an inverse-distance bound. The constant mode
is kept separately throughout the finite-volume argument.
-/

open Ising3D Finset
namespace Magnetization

noncomputable section

private theorem gibbs_weighted {L : ℕ} [NeZero L] (K h : ℝ)
    (F : Finset (InfraSite L) → ℝ) :
    weighted (fun S => p2E_weight L K h S / exAH_Z L K h) F = p2E_gibbs L K h F := by
  simp only [weighted, p2E_gibbs, ← mul_div_assoc, sum_div]

private theorem centered_covariance {ι : Type} (K h : ℝ) (N : ℕ)
    (s : Finset ι) (p : ι → (Fin 3 → ℤ)) :
    (∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j)) =
      p2E_gibbs (2 * (N+2)) K h (fun S =>
        (∑ i ∈ s, (spin S (infraEmbed _ (p i)) - spatial
          (fun T : Finset (InfraSite (2 * (N+2))) => spin T) S)) ^ 2) +
        (s.card : ℝ) ^ 2 * (deriv (torusMag K N) h / ((2 * (N+2) : ℕ) : ℝ)^3) := by
  let L := 2 * (N + 2)
  let w (S : Finset (InfraSite L)) := p2E_weight L K h S / exAH_Z L K h
  have hp (x y : InfraSite L) : weighted w (fun S => spin S x * spin S y) =
      torusCov K h N (x-y) + torusMag K N h ^ 2 := by
    rw [gibbs_weighted K h, field_pair_mean K h x y, torusCov, sub_add_cancel]
  have hc := centered_second_moment w (fun S => spin S) (torusMag K N h) (torusCov K h N)
    hp s (fun i => infraEmbed L (p i))
  simp only [liftedCov, infraEmbed_sub, torusSusceptibility_eq_sum]
  rw [gibbs_weighted K h, exAH_pt_card_site, Nat.cast_pow] at hc
  exact hc

/-- The kernel used for both test observables. -/
def flowKernel (C : ℝ) (u v : Fin 3 → ℤ) : ℝ := C / (1 + dist u v)

/-- The constant Fourier mode contributes the squared mass divided by
the torus volume, multiplied by the actual finite susceptibility. -/
theorem infrared {ι : Type} {K C : ℝ} (hK : 0 < K) (hC : 10000 ≤ K * C)
    (h : ℝ)
    {N k R : ℕ} (hL : 2 * (N + 2) = 2 ^ k) (hR : 4 * R < 2 * (N + 2))
    (s : Finset ι) (p : ι → (Fin 3 → ℤ)) (hp : ∀ i ∈ s, p i ∈ Magnetization.cube R) :
    (∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j)) ≤
      (∑ i ∈ s, ∑ j ∈ s, flowKernel C (p i) (p j)) +
        (s.card : ℝ)^2 * (deriv (torusMag K N) h / ((2 * (N+2) : ℕ) : ℝ)^3) := by
  rw [centered_covariance]
  refine add_le_add_left ?_ _
  let L := 2 * (N + 2)
  let g := infraFlow L 1 k
  let q := fun i => infraEmbed L (p i)
  have hflow := field_flow_bound L (dvd_mul_right _ _) (by unfold L; omega) hK h
    (translates g s q)
  simp_rw [translates_spin g s q (unit_flow hL)] at hflow
  apply le_of_mul_le_mul_left _ hK
  apply hflow.trans
  rw [translates_energy, Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => ?_
  refine (flow_overlap hL hR (hp i hi) (hp j hj)).trans ?_
  rw [flowKernel, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hC (by positivity)

end
end Magnetization
