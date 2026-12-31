import Magnetization.CertificateClusters
import Ising.PaperII.Moments.Tori.Lattice
import Ising.PaperII.Results.Definitions.Identification

/-!
# Inner-disk estimate for the bulk activity coefficients

The whole torus has empty boundary, so the cluster estimates in the
plus exterior cannot be applied to it directly. Instead, identify the
coefficient at order j with the pinned quotient in the lattice ball of
radius j - 1 by the LLQS locality theorem, then specialize the temperature.
-/

noncomputable section

namespace Magnetization.Certificate.Inner

open Ising3D Polynomial Real

/-- The minus sign is due to the convention for LLQS Newton sums. -/
theorem G_eq_neg_local {j : ℕ} (hj : 0 < j) (A : Finset Site) (x : Site)
    (hA : exAH_ball x (j - 1) ⊆ A) :
    IsingGalois.G j = (-localCoeff A x j).map (Int.castRingHom ℚ) := by
  have h : -localCoeff A x j = exAE_q j := exAH_rooted j hj A x hA
  rw [h, IsingGalois.ch_G_eq j hj]

/-- Section 5 inner estimate for the normalized thermodynamic activity frequency. -/
theorem G_inner {j : ℕ} (hj : 0 < j) {Y : ℂ} (hY : ‖Y‖ ≤ R) :
    ‖aeval Y (IsingGalois.G j)‖ ≤ exp (j * F) := by
  let A := exAH_ball 0 (j - 1)
  rw [G_eq_neg_local hj A 0 (by rfl), Polynomial.map_neg, map_neg, norm_neg, aeval_def, eval₂_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  exact cubic_root_bound hY A (exAH_self_mem_ball 0 _) j

end Magnetization.Certificate.Inner
