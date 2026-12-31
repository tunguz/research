import Magnetization.FourierFiniteInverse
import Magnetization.FourierFiniteMesh

/-! # Finite Green kernel as a centered Fourier sum

The two-sided inverse on the mean-zero subspace has a real, even kernel.
Pairing opposite frequencies gives its exact complex mesh representation,
with the same normalization and phase as the infinite-volume integral.
-/

noncomputable section
namespace Magnetization.Fourier

open Ising3D
open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

/-- Symmetry of the torus inverse under reflection. -/
theorem green_neg (x : InfraSite L) : green (-x) = green x := by
  simp only [green, mode_neg, Complex.conj_re]

/-- Fourier representation of the finite Green kernel. -/
theorem green_eq_sum (x : InfraSite L) :
    (green x : ℂ) =
      (∑ k : InfraSite L, mode k x / (eigen k : ℂ)) / ((L : ℂ)^3) := by
  have hs : conj (∑ k : InfraSite L, mode k x / (eigen k : ℂ)) =
      ∑ k : InfraSite L, mode k x / (eigen k : ℂ) := by
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
    change conj (mode k x / (eigen k : ℂ)) = mode (-k) x / (eigen (-k) : ℂ)
    rw [map_div₀, Complex.conj_ofReal, eigen_neg, mode_comm (-k), mode_neg, mode_comm x]
  have hc : Fintype.card (InfraSite L) = L ^ 3 := by simp [InfraSite, ZMod.card]
  rw [green, Complex.ofReal_div, hc, Complex.ofReal_natCast, Nat.cast_pow]
  congr 1
  simpa only [Complex.re_sum, Complex.div_ofReal_re] using Complex.conj_eq_iff_re.mp hs

/-- The inverse entry at a lattice displacement is exactly the centered mesh sum. -/
theorem green_embed (L : ℕ) [NeZero L] (x : Site) :
    (green (infraEmbed L x) : ℂ) = meshSum L x := by
  rw [green_eq_sum, meshSum_eq]

/-- Real form of the mesh representation. -/
theorem green_embed_re (L : ℕ) [NeZero L] (x : Site) :
    green (infraEmbed L x) = (meshSum L x).re := by
  rw [← green_embed, Complex.ofReal_re]

end Magnetization.Fourier
