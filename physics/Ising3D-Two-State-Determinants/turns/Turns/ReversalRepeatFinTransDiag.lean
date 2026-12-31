import Turns.ReversalRepeatFinTransDiagBase

/-! # Homogeneous slices of the three varying factors -/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Diag

open MvPolynomial

private def image (p : Polynomial ℕ) : Poly := p.eval₂ (Nat.castRingHom Poly) (X 4)

private theorem factor_image (a r j : ℕ) :
    image (factor a r j) = (1+X 4)^a * (2*(X 4-1))^r * (2*(X 4^2-1)+X 4)^j := by
  simp only [image, factor, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
  have hz : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  rw [show 1+2*(X 4 : Poly) = 2*(X 4-1) by linear_combination hz,
    show 1+(X 4 : Poly)+2*X 4^2 = 2*(X 4^2-1)+X 4 by linear_combination hz]

private theorem piece (n i d c : ℕ) :
    weightedHomogeneousComponent weight n ((c : Poly) * X 4^i * X 1^d) =
      if n = i + d then (c : Poly) * X 4^i * X 1^d else 0 := by
  have hc := isWeightedHomogeneous_C weight (c : ZMod 3)
  rw [map_natCast] at hc
  have hx := isWeightedHomogeneous_X (ZMod 3) weight
  have hh : IsWeightedHomogeneous weight ((c : Poly)*X 4^i*X 1^d) (i+d) := by
    simpa [weight] using (hc.mul ((hx 4).pow i)).mul ((hx 1).pow d)
  exact weightedHomogeneousComponent_of_mem hh

private theorem slice (p : Polynomial ℕ) (n c d : ℕ) :
    weightedHomogeneousComponent weight n ((c : Poly) * image p * X 1^d) =
      if d ≤ n then ((c * p.coeff (n-d) : ℕ) : Poly) * X 4^(n-d) * X 1^d else 0 := by
  rw [image, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.mul_sum, Finset.sum_mul, map_sum]
  simp only [show ∀ x : ℕ, (Nat.castRingHom Poly) x = (x : Poly) by intro x; rfl, ← mul_assoc, ← Nat.cast_mul, piece]
  rw [Finset.sum_eq_single (n-d)]
  · split_ifs <;> first | rfl | omega
  · intro i _ hi
    rw [ite_eq_right (by omega)]
  · intro h
    simp [Polynomial.notMem_support_iff.mp h]

private theorem entry_value (a r h n d : ℕ) :
    weightedHomogeneousComponent weight n
      (((Nat.choose h d * 2^d : ℕ) : Poly) * image (factor a r (h-d)) * X 1 ^ d) =
    (entry a r h n d : Poly) * X 4^(n-d) * X 1^d := by
  rw [slice, entry, digit_eq]
  split
  · rw [← map_natCast (C : ZMod 3 →+* Poly), ← map_natCast (C : ZMod 3 →+* Poly),
      ZMod.natCast_mod]
  · simp

private theorem entries (a r h n : ℕ) (l : List ℕ) :
    ((l.filterMap (fun d => let c := entry a r h n d
      if c = 0 then none else some (n-d,d,c))).map
      (fun v => (v.2.2 : Poly) * X 4 ^ v.1 * X 1 ^ v.2.1)).sum =
    (l.map (fun d => (entry a r h n d : Poly) * X 4^(n-d) * X 1^d)).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hc : entry a r h n d = 0
    · simp only [List.filterMap_cons, hc, ite_true, List.map_cons, List.sum_cons, Nat.cast_zero,
        zero_mul, zero_add]
      exact ih
    · simp only [List.filterMap_cons, ite_eq_right hc, List.map_cons, List.sum_cons]
      exact congrArg (_ + ·) ih

theorem terms_eq (a r h n : ℕ) :
    weightedHomogeneousComponent weight n
      ((1+X 4)^a * (2*(X 4 - 1))^r * (2*(X 4^2-1) + X 4 - X 1)^h : Poly) =
      ((terms a r h n).map (fun v => (v.2.2 : Poly) * X 4 ^ v.1 * X 1 ^ v.2.1)).sum := by
  have hz : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  have he : 2*((X 4 : Poly)^2-1)+X 4-X 1 = 2*X 1 + (2*(X 4^2-1)+X 4) := by
    linear_combination - X 1 * hz
  rw [terms, entries, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, he,
    add_pow _ _ h, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← entry_value, factor_image, mul_pow (2 : Poly) (X 1) d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  ring

end Turns.Reversal.Poles.Secondary.Diag
