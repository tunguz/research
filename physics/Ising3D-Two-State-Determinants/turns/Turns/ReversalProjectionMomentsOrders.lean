import Turns.ReversalProjectionMomentsSigned
import Turns.ReversalDecayIntegral

/-!
# Two independent integral multiples for every Laurent coefficient

N is the total parameter degree. Clearing Yᴺ moves thermal index a
to a+N. Both N and the original index a clear the coefficient, even
when a is negative and regardless of ramification in the base ring.
-/

noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries RepeatDegree Finset

variable {R : Type*} [CommRing R] [Algebra ℚ R] (S : Subring R)
    {Z : Double (A R)} (h₀ : constantCoeff Z = 1)
    (hz : Z ∈ psRing (psRing (phRing (psRing (psRing S)))))

include h₀ hz in
theorem weighted_n (y n k j : ℕ) (e : Exponents) :
    (n : R) * coeff j (coeff k ((logSlice Z y n).coeff e)) ∈ S := by
  have h := (Diff.eu (phRing (psRing (psRing S)))).log_mem h₀ hz y
  have H := mem_psRing.mp (mem_psRing.mp (mem_phRing.mp (mem_psRing.mp h n) e) k) j
  rw [Diff.coeff_eu, AddMonoidAlgebra.coeff_natCast_mul, coeff_natCast_mul, coeff_natCast_mul] at H
  exact H

include h₀ hz in
theorem weighted_moment (m r y n j : ℕ) :
    (r:R) * coeff j (test R⟦X⟧ m r (logSlice Z y n)) ∈ S := by
  apply test_integral S
  · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.1,rfl⟩,fun _ _ => rfl⟩ y n k j e
  · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.2.1,rfl⟩,fun _ _ => rfl⟩ y n k j e
  · exact fun k e => weighted_phase S h₀ hz ⟨⟨fun x => x.2.2,rfl⟩,fun _ _ => rfl⟩ y n k j e
  · exact fun k e => weighted_k S h₀ hz y n k j e

variable {M B ρ ℓ p E q : R} (hM : M ∈ S) (hB : B ∈ S) (hρ : ρ ∈ S) (hℓ : ℓ ∈ S)
    (hp : p ∈ S) (hE : E ∈ S) (hq : q ∈ S)

include hM hB hρ hℓ hp hE hq

theorem piece_both (m r n j y : ℕ) :
    ((n+r:R) * coeff y (piece M B ρ ℓ p E q m r n j) ∈ S) ∧
    (((y:R)-r-j) * coeff y (piece M B ρ ℓ p E q m r n j) ∈ S) := by
  rw [piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose, add_mul, sub_mul, sub_mul]
  have h := graded_integral S hM hB hρ hℓ hp hE hq
  have hr := weighted_moment S (graded_constant _) h m r y n j
  exact ⟨S.add_mem (test_smul _ S m r j _ (fun k e => weighted_n S (graded_constant _) h y n k j e)) hr,
    S.sub_mem (S.sub_mem
      (test_smul _ S m r j _ (fun k e => weighted_y S (graded_constant _) h y n k j e)) hr)
      (test_smul _ S m r j _ (fun k e => weighted_j S (graded_constant _) h y n k j e))⟩

theorem cleared_both (N m i : ℕ) :
    ((N:R) * coeff i (cleared M B ρ ℓ p E q N m) ∈ S) ∧
    (((i:R)-N) * coeff i (cleared M B ρ ℓ p E q N m) ∈ S) := by
  have term (b : Idx) (hb : b ∈ window N) :
      let t := coeff i (X^(N-move b) * C (ρ^move b) *
        piece M B ρ ℓ p E q m b.1.2 b.1.1 b.2)
      (N:R)*t ∈ S ∧ ((i:R)-N)*t ∈ S := by
    dsimp only
    rw [mul_assoc, coeff_X_pow_mul']
    split
    · rename_i hi
      rw [coeff_C_mul, mul_left_comm (N:R), mul_left_comm ((i:R)-N)]
      have hm := move_le N b hb
      have ht := piece_both S hM hB hρ hℓ hp hE hq m b.1.2 b.1.1 b.2 (i-(N-move b))
      have hN := ((index_iff N b).mp hb).1
      have hN' : (b.1.1 : R) + b.1.2 = N := by rw [← Nat.cast_add, hN]
      have he : (↑(i-(N-move b)) : R) - b.1.2 - b.2 = (i:R)-N := by
        rw [Nat.cast_sub hi, Nat.cast_sub hm, move, Nat.cast_add]
        ring
      rw [hN',he] at ht
      exact ⟨S.mul_mem (S.pow_mem hρ _) ht.1, S.mul_mem (S.pow_mem hρ _) ht.2⟩
    · simp
  simp only [cleared, map_sum, mul_sum]
  exact ⟨S.sum_mem fun b hb => (term b hb).1, S.sum_mem fun b hb => (term b hb).2⟩

/-- Uniform logarithm denominator across the whole Y-series. -/
theorem degree_integral (N m : ℕ) :
    (N : R⟦X⟧) * nonnegative M B ρ ℓ p E q N m ∈ psRing S := by
  intro i
  rw [coeff_natCast_mul, nonnegative, Decay.PoleGroup.coeff_tail]
  exact (cleared_both S hM hB hρ hℓ hp hE hq N m (i+N)).1

end Turns.Reversal.ProjectionMoments.Pole.Explicit
