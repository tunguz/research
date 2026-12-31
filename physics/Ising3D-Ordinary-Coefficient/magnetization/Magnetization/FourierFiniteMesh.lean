import Magnetization.FourierFiniteDefs

/-! # Centered mesh and the finite torus

Translating the residue system by `-⌊L/2⌋` indexes the torus characters by
the centered mesh. Both the phase and the Laplacian symbol agree pointwise,
including at the omitted constant mode.
-/

noncomputable section
namespace Magnetization.Fourier

open Ising3D

variable {L : ℕ} [NeZero L]

private def meshResidues (L : ℕ) [NeZero L] : (Fin 3 → Fin L) ≃ InfraSite L :=
  Equiv.piCongrRight fun _ =>
    (ZMod.finEquiv L).toEquiv.trans (Equiv.subRight ((L / 2 : ℕ) : ZMod L))

open scoped Fin.CommRing in
private theorem meshResidues_apply (m : Fin 3 → Fin L) (i : Fin 3) :
    meshResidues L m i = (((m i).val - ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L) := by
  change ZMod.finEquiv L (m i) - _ = _
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ← map_natCast (ZMod.finEquiv L) (m i).val, Fin.cast_val_eq_self]

private theorem eigen_meshResidues (m : Fin 3 → Fin L) :
    eigen (meshResidues L m) = symbol (mesh L m) := by
  unfold eigen symbol
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [meshResidues_apply, ZMod.stdAddChar_coe, ← Complex.exp_ofReal_mul_I_re]
  unfold mesh
  generalize L / 2 = n
  push_cast
  congr 3
  ring

private theorem mode_meshResidues (m : Fin 3 → Fin L) (x : Site) :
    mode (meshResidues L m) (infraEmbed L x) =
      Complex.exp (Complex.I * (↑(∑ i, mesh L m i * (x i : ℝ)) : ℂ)) := by
  have h : (∑ i, meshResidues L m i * infraEmbed L x i) =
      ((∑ i, ((m i).val - ((L / 2 : ℕ) : ℤ)) * x i : ℤ) : ZMod L) := by
    simp only [meshResidues_apply, infraEmbed, Int.cast_sum, Int.cast_mul]
  rw [mode, h, ZMod.stdAddChar_coe]
  congr 1
  unfold mesh
  generalize L / 2 = n
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The centered lattice sum is the normalized inverse Fourier sum on the torus. -/
theorem meshSum_eq (L : ℕ) [NeZero L] (x : Site) :
    meshSum L x =
      (∑ k : InfraSite L, mode k (infraEmbed L x) / (eigen k : ℂ)) / ((L : ℂ)^3) := by
  unfold meshSum
  congr 1
  refine Fintype.sum_equiv (meshResidues L) _ _ fun m => ?_
  rw [mode_meshResidues, eigen_meshResidues, integrand]

end Magnetization.Fourier
