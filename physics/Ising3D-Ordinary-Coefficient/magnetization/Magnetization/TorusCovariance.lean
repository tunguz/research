import Magnetization.TorusFinite
import Magnetization.Cube
import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# The covariance sum on an even torus with uniform external field

A translation permutes both the site terms and the bond terms of the
Hamiltonian. This identifies the total-spin variance per site with a single
row of the covariance matrix. Lifting the short displacements to the
integer lattice gives the split used in Appendix A.
-/

namespace Magnetization
open Ising3D Finset

noncomputable section

section
variable {L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem spin_shift (d : InfraSite L) (S : Finset (InfraSite L)) (x : InfraSite L) :
    spin ((Equiv.addRight d).finsetCongr S) (x + d) = spin S x := by
  simp [spin, Equiv.finsetCongr_apply, Finset.mem_map_equiv]

private theorem weight_shift (K h : ℝ) (d : InfraSite L) (S : Finset (InfraSite L)) :
    p2E_weight L K h ((Equiv.addRight d).finsetCongr S) = p2E_weight L K h S := by
  let S' := (Equiv.addRight d).finsetCongr S
  have hs : ∑ x, spin S' x = ∑ x, spin S x := by
    rw [← Equiv.sum_comp (Equiv.addRight d) (spin S')]
    exact sum_congr rfl fun x _ => spin_shift d S x
  let e := (Equiv.addRight d).prodCongr (Equiv.refl (Fin 3))
  have hp : (∑ b : InfraSite L × Fin 3, spin S' b.1 * spin S' (b.1 + infraUnit L b.2)) =
      ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) := by
    rw [← Equiv.sum_comp e (fun b => spin S' b.1 * spin S' (b.1 + infraUnit L b.2))]
    refine sum_congr rfl fun b _ => ?_
    change spin S' (b.1 + d) * spin S' (b.1 + d + infraUnit L b.2) = _
    rw [add_right_comm, spin_shift d S, spin_shift d S]
  unfold p2E_weight
  rw [hs, hp]

private theorem gibbs_shift (K h : ℝ) (d : InfraSite L) (F : Finset (InfraSite L) → ℝ) :
    p2E_gibbs L K h F =
      p2E_gibbs L K h (fun S => F ((Equiv.addRight d).finsetCongr S)) := by
  unfold p2E_gibbs
  rw [← Equiv.sum_comp (Equiv.addRight d).finsetCongr (fun S => F S * p2E_weight L K h S)]
  simp only [weight_shift]

private theorem gibbs_sum {ι : Type} [Fintype ι] (K h : ℝ) (F : ι → Finset (InfraSite L) → ℝ) :
    p2E_gibbs L K h (fun S => ∑ i, F i S) = ∑ i, p2E_gibbs L K h (F i) := by
  simp only [p2E_gibbs, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Each single-site expectation equals the magnetization per site. -/
theorem field_site_mean (K h : ℝ) (x : InfraSite L) :
    p2E_gibbs L K h (fun S => spin S x) = p2E_mag L K h := by
  have hall (y : InfraSite L) :
      p2E_gibbs L K h (fun S => spin S y) = p2E_gibbs L K h (fun S => spin S x) := by
    rw [gibbs_shift K h (y - x)]
    congr 1
    funext S
    simpa using spin_shift (y - x) S x
  unfold p2E_mag p2E_totalSpin
  rw [gibbs_sum K h (fun (y : InfraSite L) S => spin S y)]
  simp only [hall, sum_const, card_univ, exAH_pt_card_site, nsmul_eq_mul, Nat.cast_pow]
  have hv : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp

theorem gibbs_pair_shift (K h : ℝ) (x y d : InfraSite L) :
    p2E_gibbs L K h (fun S => spin S (x + d) * spin S (y + d)) =
      p2E_gibbs L K h (fun S => spin S x * spin S y) := by
  rw [gibbs_shift K h d]
  simp only [spin_shift]

theorem field_pair_mean (K h : ℝ) (x y : InfraSite L) :
    p2E_gibbs L K h (fun S => spin S x * spin S y) =
      p2E_gibbs L K h (fun S => spin S 0 * spin S (x - y)) := by
  have he := gibbs_pair_shift K h 0 (x - y) y
  rw [zero_add, sub_add_cancel] at he
  simpa only [mul_comm] using he

theorem totalSpin_square (K h : ℝ) (L : ℕ) [NeZero L] :
    p2E_gibbs L K h (fun S => p2E_totalSpin L S ^ 2) =
      (L : ℝ)^3 * ∑ y : InfraSite L, p2E_gibbs L K h (fun S => spin S 0 * spin S y) := by
  have he (x : InfraSite L) :
      (∑ y, p2E_gibbs L K h (fun S => spin S x * spin S y)) =
        ∑ y, p2E_gibbs L K h (fun S => spin S 0 * spin S y) := by
    rw [← Equiv.sum_comp (Equiv.addRight x)
      (fun y => p2E_gibbs L K h (fun S => spin S x * spin S y))]
    exact sum_congr rfl fun y _ => by simpa using gibbs_pair_shift K h 0 y x
  conv_lhs =>
    simp only [p2E_totalSpin, sq, sum_mul]
    simp only [mul_sum]
  rw [gibbs_sum K h (fun x S => ∑ y, spin S x * spin S y)]
  simp_rw [fun x : InfraSite L => gibbs_sum K h (fun y S => spin S x * spin S y), he]
  simp only [sum_const, card_univ, exAH_pt_card_site, nsmul_eq_mul, Nat.cast_pow]

end

/-- Covariance between the spin at the origin and the one at displacement `x`. -/
def torusCov (K h : ℝ) (N : ℕ) (x : InfraSite (2 * (N + 2))) : ℝ :=
  p2E_gibbs (2 * (N + 2)) K h (fun S => spin S 0 * spin S x) - torusMag K N h ^ 2

/-- The periodic covariance evaluated on displacements of the integer lattice. -/
def liftedCov (K h : ℝ) (N : ℕ) (d : Fin 3 → ℤ) : ℝ :=
  torusCov K h N (infraEmbed (2 * (N + 2)) d)

/-- The covariance at two lifted sites depends only on their displacement. -/
theorem liftedCov_sub (K h : ℝ) (N : ℕ) (i j : Fin 3 → ℤ) :
    liftedCov K h N (i - j) = p2E_gibbs (2 * (N + 2)) K h
      (fun S => spin S (infraEmbed _ j) * spin S (infraEmbed _ i)) - torusMag K N h ^ 2 := by
  rw [liftedCov, torusCov, infraEmbed_sub]
  have he := gibbs_pair_shift K h 0
    (infraEmbed (2 * (N + 2)) i - infraEmbed _ j) (infraEmbed _ j)
  rw [zero_add, sub_add_cancel] at he
  rw [he]

/-- Translation invariance removes the average over base points. -/
theorem torusSusceptibility_eq_sum (K h : ℝ) (N : ℕ) :
    deriv (torusMag K N) h = ∑ x, torusCov K h N x := by
  unfold torusCov
  rw [torusMag_eq, (p2E_hasDerivAt_mag_variance _ K h).deriv, totalSpin_square,
    sum_sub_distrib, sum_const, card_univ, exAH_pt_card_site, nsmul_eq_mul, Nat.cast_pow,
    p2E_mag]
  have hv : ((2 * (N + 2) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Displacements outside the lifted cube of radius `R`. -/
def outsideSites (N R : ℕ) : Finset (InfraSite (2 * (N + 2))) :=
  univ \ (cube R).image (infraEmbed (2 * (N + 2)))

theorem torusSusceptibility_split (K h : ℝ) (N R : ℕ) (hR : 2 * R + 1 ≤ 2 * (N + 2)) :
    deriv (torusMag K N) h = (∑ d ∈ cube R, liftedCov K h N d) +
      ∑ x ∈ outsideSites N R, torusCov K h N x := by
  have inj : Set.InjOn (infraEmbed (2 * (N + 2))) (↑(cube R) : Set (Fin 3 → ℤ)) :=
    infraEmbed_injOn hR
  rw [torusSusceptibility_eq_sum]
  have hs := sum_add_sum_compl ((cube R).image (infraEmbed (2 * (N + 2)))) (torusCov K h N)
  rw [sum_image inj] at hs
  exact hs.symm

end
end Magnetization
