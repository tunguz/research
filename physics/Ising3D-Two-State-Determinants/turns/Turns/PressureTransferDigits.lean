import Ising.Shared.Lattice.Coefficients.BoxDigits
import Ising.Shared.Pressure.Convergence.IsoPolyBridge
import Ising.Shared.Lattice.Series.HtLogBridge

/-!
# Encoding the isotropic box polynomial by a single natural number

When only the total degree matters, assigning all three variables the same
weight makes each even subgraph contribute to exactly one digit. This keeps
the size of each transfer entry quadratic in the number of bonds.
-/

namespace Turns.Pressure
open Ising3D Finset

/-- Full isotropic polynomial evaluated at a common base larger than every coefficient. -/
def isoCode (L W Z : ℕ) : ℕ :=
  let B := boxB L W Z
  stripModel W Z B B B L

/-- Extract the count of even subgraphs with exactly `2 * n` bonds. -/
def isoCount (L W Z n : ℕ) : ℕ :=
  let B := boxB L W Z
  isoCode L W Z / B ^ (2 * n) % B

theorem isoCount_eq (L W Z n : ℕ) :
    (isoPoly (bonds (box ![L, W, Z]))).coeff n = (isoCount L W Z n : ℤ) := by
  classical
  let Λ := box ![L, W, Z]
  let G := evenSubsets (bonds Λ)
  let B := boxB L W Z
  let H := insert n (G.image fun E ↦ E.card / 2)
  let c := fun i ↦ (G.filter fun E ↦ E.card / 2 = i).card
  have hsmall : ∀ i ∈ H, c i < B := by
    intro i _
    have h1 : G.card ≤ 2 ^ (bonds Λ).card := by
      rw [← card_powerset]
      exact card_filter_le _ _
    exact lt_of_le_of_lt (((card_filter_le _ _).trans h1).trans
      (Nat.pow_le_pow_right two_pos (card_bonds_box_le_boxNb L W Z)))
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  have hcode : isoCode L W Z = ∑ E ∈ G, B ^ E.card := by
    have h := eval_htPolynomial_box_eq_stripModel L W Z (fun _ ↦ B)
    simp only [htPolynomial, evenSubgraphs_eq_evenSubsets, map_sum, map_prod,
      MvPolynomial.eval_X, prod_const] at h
    unfold isoCode
    simp only [B, G, Λ] at h ⊢
    exact_mod_cast h.symm
  have hsum : isoCode L W Z = ∑ i ∈ H, c i * B ^ (2 * i) := by
    rw [hcode, ← sum_fiberwise_of_maps_to (s := G) (t := H) (g := fun E ↦ E.card / 2)
      (fun E hE ↦ mem_insert_of_mem (mem_image_of_mem _ hE)) (fun E ↦ B ^ E.card)]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold c
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun E hE ↦ ?_
    obtain ⟨hEG, hi⟩ := mem_filter.mp hE
    rw [← hi, Nat.two_mul_div_two_of_even (isoPoly_even_card (mem_evenSubsets.mp hEG).2)]
  have hdig : isoCount L W Z n = c n := by
    unfold isoCount
    rw [hsum]
    exact sum_mul_pow_div_pow_mod_of_injOn H (fun i ↦ 2 * i) c B hsmall
      (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h) n (mem_insert_self _ _)
  rw [hdig, isoPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, sum_boole, c, G, Λ, eq_comm]

end Turns.Pressure
