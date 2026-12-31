import Turns.CentralizerKlein
import Turns.CentralizerSpin

/-! # Uniqueness of the faithful projective cubic action

After the Klein subgroup is normalized, a generating quarter-turn has
only two possible images, inverse to one another. Conjugation by coordinate
half-turns changes these two choices independently. This proves equivalence
to the standard action directly on the two generators.
-/

namespace Turns.Centralizer

open Matrix Cube
open scoped MatrixGroups

private theorem align {σ κ : G →* PGL(2, ℂ)} (hκ : Function.Injective κ)
    (hh : ∀ i : Fin 3, σ (flip i) = κ (flip i)) :
    ∃ g : G, ∀ r : G, σ r = κ (g * r * g⁻¹) := by
  have roots (r : G) (i : Fin 3) (hr : r * r = flip i) :
      σ r = κ r ∨ σ r = (κ r)⁻¹ := by
    have hn : κ (flip i) ≠ 1 :=
      fun h => flip_ne_one i (hκ (h.trans (map_one κ).symm))
    exact projective_roots hn (by rw [← map_mul, flip_sq, map_one])
      (by rw [← map_mul, hr, hh]) (by rw [← map_mul, hr])
  obtain ⟨g, h₀, h₂⟩ : ∃ g : G, σ Q0 = κ (g * Q0 * g⁻¹) ∧ σ Q2 = κ (g * Q2 * g⁻¹) := by
    rcases roots Q0 0 Q0_sq with h₀ | h₀ <;> rcases roots Q2 2 Q2_sq with h₂ | h₂
    · exact ⟨1, by simpa using h₀, by simpa using h₂⟩
    · exact ⟨flip 0, by rw [Q0_flip0, h₀], by rw [Q2_flip0, map_inv, h₂]⟩
    · exact ⟨flip 2, by rw [Q0_flip2, map_inv, h₀], by rw [Q2_flip2, h₂]⟩
    · have he₀ : flip 1 * Q0 * (flip 1)⁻¹ = Q0⁻¹ := by decide +kernel
      have he₂ : flip 1 * Q2 * (flip 1)⁻¹ = Q2⁻¹ := by decide +kernel
      exact ⟨flip 1, by rw [he₀, map_inv, h₀], by rw [he₂, map_inv, h₂]⟩
  refine ⟨g, generated h₀ h₂ ?_⟩
  intro a b ha hb
  rw [map_mul, ha, hb, ← map_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Every faithful projective action of the proper cubic rotations has
a single basis in which every lift acts on signed Pauli directions by
the specified rotation. -/
theorem faithful_spin {ρ : G →* PGL(2, ℂ)} (hinj : Function.Injective ρ) :
    ∃ P : GL₂, ∀ (g : G) (R : GL₂), ProjGenLinGroup.mk R = ρ g →
      ∀ u : Ray, inBasis P (R : Mat) * Spin.U u =
        Spin.U (rotate g u) * inBasis P (R : Mat) := by
  obtain ⟨P, hp⟩ := klein_basis hinj
  obtain ⟨κ, hκ⟩ := spin_representation
  have hh (i : Fin 3) : change P ρ (flip i) = κ (flip i) :=
    (hp i).trans ((hκ (flip i) (pauli i)).mpr (axis_flip i))
  obtain ⟨g, hg⟩ := align (spin_injective hκ) hh
  obtain ⟨Q, hQ⟩ := ProjGenLinGroup.mk_surjective (κ g)
  refine ⟨P * Q, fun r R hR => ?_⟩
  apply (hκ r ((P * Q)⁻¹ * R * (P * Q))).mp
  rw [map_mul, map_mul, hR, ← change_apply, change_mul, change_apply, hg, map_inv, hQ]
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

end Turns.Centralizer
