import Magnetization.Centered
import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# Superposing translates of a unit flow

The divergence of the translated flow acts on a spin configuration
as a sum of spins minus their spatial average. The energy expands as a
sum of pairwise overlaps.
-/

open Ising3D Finset

namespace Magnetization

noncomputable section

variable {L : ℕ} [NeZero L] {ι : Type}
variable (g : InfraSite L → Fin 3 → ℝ) (s : Finset ι) (p : ι → InfraSite L)

/-- Add the translates indexed by a finite list of sites. -/
def translates (x : InfraSite L) (i : Fin 3) : ℝ :=
  ∑ a ∈ s, g (x - p a) i

omit [NeZero L] in
theorem translates_div (x : InfraSite L) :
    infraDiv (translates g s p) x = ∑ a ∈ s, infraDiv g (x - p a) := by
  simp only [infraDiv, translates, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [sub_right_comm x]

/-- The product on the left of the flow inequality involves the
*spatially centered* spin, as required for the zero-mode correction. -/
theorem translates_spin (hg : ∀ x, infraDiv g x =
    (if x = 0 then 1 else 0) - 1 / (Fintype.card (InfraSite L) : ℝ))
    (S : Finset (InfraSite L)) :
    (∑ x, spin S x * infraDiv (translates g s p) x) =
      ∑ a ∈ s, (spin S (p a) - spatial (fun T : Finset (InfraSite L) => spin T) S) := by
  simp_rw [translates_div, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [hg, sub_eq_zero, mul_sub, sum_sub_distrib]
  simp [mul_ite, spatial, ← sum_mul, div_eq_mul_inv]

/-- The energy quadratic form in terms of pairwise overlaps. -/
theorem translates_energy :
    infraEnergy (translates g s p) = ∑ a ∈ s, ∑ b ∈ s,
      ∑ x : InfraSite L, ∑ i : Fin 3, g (x - p a) i * g (x - p b) i := by
  let f (a b : ι) (x : InfraSite L) (i : Fin 3) := g (x - p a) i * g (x - p b) i
  have he (x : InfraSite L) : ∑ i, (translates g s p x i)^2 =
      ∑ a ∈ s, ∑ b ∈ s, ∑ i, f a b x i := by
    simp only [translates, sq]
    simp_rw [sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  unfold infraEnergy
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

end
end Magnetization
