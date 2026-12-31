import Turns.ReversalDecayUniform

/-! # The grouped projection commutes with the Euler derivative. -/

noncomputable section
namespace Turns.Decay
open scoped PowerSeries Polynomial
open Polynomial

variable {R : Type*} [CommRing R] {p A B : R[X]} {f : R⟦X⟧}

theorem degree_euler (p : R[X]) : (X * derivative p).degree ≤ p.degree := by
  apply (degree_le_iff_coeff_zero _ _).mpr
  rintro (_ | n) hn
  · simp
  rw [coeff_X_mul, coeff_derivative, coeff_eq_zero_of_degree_lt hn, zero_mul]

theorem euler_fraction (hp : f * ↑A = (↑p : R⟦X⟧)) :
    PowerSeries.X * d⁄dX f * (↑(A*A : R[X]) : R⟦X⟧) =
      (↑((X * derivative p)*A - p*(X * derivative A) : R[X]) : R⟦X⟧) := by
  have he := congrArg (fun x => PowerSeries.derivative x) hp
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
    PowerSeries.derivative_coe] at he
  simp only [coe_mul, coe_sub, coe_X]
  rw [← he, ← hp]
  ring

theorem Proper.euler [Nontrivial R] (h : Proper A f) (ha : IsUnit A.leadingCoeff) :
    Proper (A*A) (PowerSeries.X * d⁄dX f) := by
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨_,euler_fraction hp,?_⟩
  rw [degree_mul' (ha.mul ha).ne_zero]
  have he := WithBot.add_lt_add_right (ne_bot_of_gt hd) hd
  exact (degree_sub_le _ _).trans_lt (max_lt
    ((degree_mul_le _ _).trans_lt ((add_le_add_left (degree_euler p) _).trans_lt he))
    ((degree_mul_le _ _).trans_lt ((add_le_add_right (degree_euler A) _).trans_lt he)))

theorem Regular.euler (h : Regular B f) : Regular (B*B) (PowerSeries.X * d⁄dX f) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,euler_fraction hp⟩

namespace PoleGroup
variable [Nontrivial R] (G : PoleGroup R)

theorem left_euler (hf : f ∈ G.split.left) : PowerSeries.X * d⁄dX f ∈ G.split.left := by
  obtain ⟨A,hA,hp⟩ := G.left_iff.mp hf
  exact G.left_iff.mpr ⟨_, G.pole.mul_mem hA hA,hp.euler (G.lead A hA)⟩

theorem right_euler (hf : f ∈ G.split.right) : PowerSeries.X * d⁄dX f ∈ G.split.right := by
  obtain ⟨B,hB,hp⟩ := G.right_iff.mp hf
  exact G.right_iff.mpr ⟨_, G.away.mul_mem hB hB,hp.euler⟩

theorem part_euler (hf : f ∈ G.split.ambient) :
    G.split.part (PowerSeries.X * d⁄dX f) = PowerSeries.X * d⁄dX (G.split.part f) := by
  obtain ⟨h₁,h₂⟩ := G.split.part_mem hf
  exact G.part_of_split (G.left_euler h₁) (by simpa only [map_sub,mul_sub] using G.right_euler h₂)

end PoleGroup
end Turns.Decay
