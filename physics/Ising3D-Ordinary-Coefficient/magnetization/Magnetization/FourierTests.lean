import Magnetization.FourierFiniteDefs
import Magnetization.TorusCovariance

/-!
# Testing the Fourier quadratic form on a list of sites

The multiplicity vector counts repeated sites with multiplicity. This
lets us treat cube indicators and the shell averages in the same formula.
-/
noncomputable section
namespace Magnetization.Fourier

open Ising3D Finset

variable {ι : Type} {L : ℕ} [NeZero L]

def visits (s : Finset ι) (p : ι → Site) (x : InfraSite L) : ℝ :=
  ∑ i ∈ s, if infraEmbed L (p i) = x then 1 else 0

theorem visits_apply (s : Finset ι) (p : ι → Site) (f : InfraSite L → ℝ) :
    (∑ x, visits s p x * f x) = ∑ i ∈ s, f (infraEmbed L (p i)) := by
  simp only [visits, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem visits_mass (s : Finset ι) (p : ι → Site) :
    (∑ x : InfraSite L, visits s p x) = (s.card : ℝ) := by
  simpa using visits_apply s p (fun _ : InfraSite L => (1 : ℝ))

theorem visits_green (s : Finset ι) (p : ι → Site) :
    (∑ x : InfraSite L, visits s p x * solve (visits s p) x) =
      ∑ i ∈ s, ∑ j ∈ s, green (infraEmbed L (p i - p j)) := by
  rw [visits_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [infraEmbed_sub]
  rw [← visits_apply s p (fun y => green (infraEmbed L (p i) - y))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem gibbs_list (K h : ℝ) (s : Finset ι) (F : ι → Finset (InfraSite L) → ℝ) :
    p2E_gibbs L K h (fun S => ∑ i ∈ s, F i S) = ∑ i ∈ s, p2E_gibbs L K h (F i) := by
  simp only [p2E_gibbs, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem visits_variance (K h : ℝ) (N : ℕ) (s : Finset ι) (p : ι → Site) :
    let L := 2 * (N+2)
    p2E_gibbs L K h (fun S => (∑ x, visits s p x * spin S x)^2) -
      (p2E_gibbs L K h (fun S => ∑ x, visits s p x * spin S x))^2 =
        ∑ i ∈ s, ∑ j ∈ s, liftedCov K h N (p i - p j) := by
  intro L
  let f := fun i (S : Finset (InfraSite L)) => spin S (infraEmbed L (p i))
  have hm : p2E_gibbs L K h (fun S => ∑ x, visits s p x * spin S x) =
      (s.card : ℝ) * torusMag K N h := by
    simp_rw [visits_apply s p (spin _)]
    rw [gibbs_list K h s f]
    simp [f, field_site_mean, torusMag_eq, L]
  have hs (S : Finset (InfraSite L)) :
      (∑ x, visits s p x * spin S x)^2 = ∑ i ∈ s, ∑ j ∈ s, f j S * f i S := by
    rw [visits_apply s p (spin S), sq, Finset.mul_sum]
    simp only [f, Finset.sum_mul]
  have hp (i : ι) : p2E_gibbs L K h (fun S => ∑ j ∈ s, f j S * f i S) =
      ∑ j ∈ s, p2E_gibbs L K h (fun S => f j S * f i S) :=
    gibbs_list K h s (fun j S => f j S * f i S)
  rw [hm]
  simp_rw [hs, liftedCov_sub, Finset.sum_sub_distrib]
  rw [gibbs_list K h s (fun i S => ∑ j ∈ s, f j S * f i S)]
  simp_rw [hp]
  congr 1
  simp only [sum_const, nsmul_eq_mul]
  ring

end Magnetization.Fourier
