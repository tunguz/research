import Turns.ReversalWalkJacCube
import Turns.ReversalWalkDiffThree
import Turns.ReversalWalkSmall

/-!
# Divided ternary rows in every degree

At even index 2m the trace congruence for powers 18 and 6 applies to
the m-th power of the Laurent matrix. Each generic-entry derivative
carries its full walk length, so division by three preserves the
vanishing of all derivatives modulo three. The Jacobian calculation
descends this to the invariant variables.
-/
noncomputable section
namespace Turns.Reversal
open MvPolynomial Walk

/-- Congruence for the pair of traces at lengths 18m and 6m. -/
theorem power_moment_congruence {R : Type*} [CommRing R]
    (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (S : Blocks R) (m : ℕ) :
    9 ∣ moment S (18*m) - φ (moment S (6*m)) := by
  have h := CycleRow.matrix_congruence (CycleRow.triple φ)
    (CycleRow.triple_congruent φ hφ) (symbol S ^ m)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m 18, Nat.mul_comm m 6] at h
  exact CycleRow.ct_congruence φ _ _ h

/-- Removing the six choices of the first ray leaves one ternary digit. -/
theorem rooted_power_divided {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (φ : R →+* R) (hφ : ∀ a, 3 ∣ a^3 - φ a) (S : Blocks R) (m : ℕ)
    {a b : R} (ha : moment S (18*m) = 6*a) (hb : moment S (6*m) = 6*b) :
    3 ∣ a - b ^ 3 := by
  obtain ⟨s,hs⟩ := power_moment_congruence φ hφ S m
  rw [ha,hb,map_mul,map_ofNat] at hs
  have hd : 3 ∣ a - φ b := by
    refine ⟨a - φ b - s, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (3 : R) ≠ 0)
    linear_combination -hs
  simpa using dvd_sub hd (hφ b)

theorem T_divided_even (m : ℕ) : (3 : Poly) ∣ T (18*m) - T (6*m)^3 := by
  apply dvd_of_gen
  rw [eval₂_sub, eval₂_pow]
  exact rooted_power_divided CycleRow.polynomialLift CycleRow.polynomialLift_congruent _ m
    (moment_eq (gen 0) (gen 1) (gen 2) _) (moment_eq (gen 0) (gen 1) (gen 2) _)

theorem T_divided_derivative (m : ℕ) {u : Poly}
    (hu : T (18*m) - T (6*m)^3 = 3*u) (i : Fin 9) :
    (3 : Poly) ∣ pderiv i u := by
  apply dvd_pderiv_coords
  intro j
  have h := congrArg (eval₂Hom (Int.castRingHom Generic)
    (coords (gen 0) (gen 1) (gen 2))) hu
  rw [map_sub, map_pow, map_mul, map_ofNat] at h
  refine Differential.divided_dvd_three j ?_ ?_ h
  · apply dvd_trans _ (T_entry_dvd j (18*m))
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact dvd_mul_right _ _
  · apply dvd_trans _ (T_entry_dvd j (6*m))
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact dvd_mul_right _ _

/-- Both integrality and the cube relation for every divided row. -/
theorem all_divided (n : ℕ) :
    ∃ u : Poly, T (9*n) - T (3*n)^3 = 3*u ∧
      ∃ g : MvPolynomial (Fin 9) (ZMod 3), MvPolynomial.map (Int.castRingHom (ZMod 3)) u = g ^ 3 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 9*(2*m) = 18*m by omega, show 3*(2*m) = 6*m by omega]
    obtain ⟨u, hu⟩ := T_divided_even m
    exact ⟨u, hu, exists_cube u (T_divided_derivative m hu)⟩
  · refine ⟨0, ?_, 0, by simp⟩
    rw [T_odd _ (by omega), T_odd _ (by omega)]
    simp

end Turns.Reversal
