import Magnetization.CertificateInduce
import Magnetization.CertificateFinite
import Magnetization.CertificateReal

/-!
# The two complex-temperature estimates for the cubic model

A finite volume with plus exterior is an induced subgraph of the infinite
cubic graph. The LLQS polynomial, in contrast, is defined on a torus of
side 2j+1. The outer and real estimates apply to both graphs.
-/

noncomputable section
namespace Magnetization.Certificate

open Outer IsingGalois Polynomial Real

theorem G_diameter {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖aeval (y : ℂ) (IsingGalois.G j)‖ ≤ 1 := by
  let ℓ := 2*j+1
  have : NeZero ℓ := ⟨by unfold ℓ; omega⟩
  have h := logDeriv_real (torusGraph ℓ) (torus_nbr_le ℓ) hj hy
  have hcard : Fintype.card (Torus ℓ) = ℓ^3 := by simp [Torus, ZMod.card]
  rw [hcard, Nat.cast_pow] at h
  change ‖aeval (y : ℂ) (newtonSum ℓ j)‖ ≤ 1
  rw [newton_eval, norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos ℓ)) 3), mul_one]
  exact h

theorem G_growth_of_inner {j : ℕ} (hj : 0 < j)
    (hi : ∀ Y : ℂ, ‖Y‖ ≤ Inner.R → ‖aeval Y (IsingGalois.G j)‖ ≤ exp (j * Inner.F))
    {Y : ℂ} (hY : ‖Y‖ < 1) :
    ‖aeval Y (IsingGalois.G j)‖ ≤ exp (0.99 * j * diskGrowth Y) :=
  G_disk_growth hj (fun _ hy ↦ G_diameter hj hy) hi hY

/-- Apply the three boundary bounds to a cubic subvolume with plus
exterior. Both the frequency and the zero-free disk are recovered. -/
theorem cubic_of_clusters
    (hc : ∀ A : Finset Ising3D.Site, ∀ x ∈ A, Inner.ClusterEstimates Inner.cubic A x)
    {A : Finset Ising3D.Site} (hA : A.Nonempty) {Y : ℂ} (hY : ‖Y‖ < 1) :
    ComplexEstimate (Inner.cubic.induce (A : Set Ising3D.Site)) Y := by
  let G := Inner.cubic.induce (A : Set Ising3D.Site)
  have : Nonempty A := hA.to_subtype
  have hdeg : ∀ i, (nbr G Finset.univ i).card ≤ 6 :=
    induced_degree Inner.cubic A (Inner.cubic_degree A)
  refine finite_of_inner G hdeg (fun _ hj _ hy ↦ logDeriv_real G hdeg hj hy) ?_ hY
  intro W hW z hz
  unfold G
  rw [induced_Qeval]
  exact (Inner.inner_disk Inner.cubic hz.le hW Inner.cubic_degree hc A).1

end Magnetization.Certificate
