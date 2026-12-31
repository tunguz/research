import Turns.ReversalProjectionMomentsCapTensor

/-! # Extracting the explicit powers of a₀ from the projected numerator -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Explicit
open PowerSeries RepeatDegree
open scoped Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

theorem cap_omega (j : ℤ) : Cap 0 (omegaSeries R⟦X⟧ j) := by
  intro k
  rw [omega_coeff, ← map_intCast (C : R →+* R⟦X⟧), ← map_pow C]
  exact Upper.const _

theorem cap_xi (j : ℤ) : Cap 0 (xi R⟦X⟧ j) := by
  rw [xi_eq]
  split
  · exact (cap_omega _).neg
  · exact Cap.zero

theorem cap_channel (m : ℕ) (i : Fin 3) (j : ℤ) : Cap 0 (channel R⟦X⟧ m i j) := by
  unfold channel
  split
  · exact cap_xi _
  · exact cap_omega _

theorem cap_test {P : Phases (A R)} (h : PhaseCap n P) (m r : ℕ) :
    Upper n (test R⟦X⟧ m r P) := by
  let a := channel R⟦X⟧ m
  have hc : Cap n (project P (a 0) (a 1) (a 2)) := by
    unfold project Finsupp.sum
    exact Cap.sum _ _ fun e _ => (((h e).mul (cap_channel m 0 _)).mul
      (cap_channel m 1 _)).mul (cap_channel m 2 _)
  exact hc r

theorem slice_regular {F : R⟦X⟧⟦X⟧} {P : R[X]}
    (h : Decay.Regular (P.map (C : R →+* R⟦X⟧)) F) (j : ℕ) :
    Decay.Regular P (coeff j (transpose R F)) := by
  obtain ⟨p,hp⟩ := h
  have h' := (Poly.coe p).slice j
  have he : ((P.map C : R⟦X⟧[X]) : R⟦X⟧⟦X⟧) = PowerSeries.map C (P : R⟦X⟧) := by
    ext1 k; rw [Polynomial.coeff_coe, Polynomial.coeff_map, coeff_map, Polynomial.coeff_coe]
  rw [← hp, he, map_mul (transpose R), transpose_map_C, coeff_mul_C] at h'
  exact h'.polynomial

theorem D_map (M B : R) (m : ℕ) : (D M B m).map C = D (C M) (C B) m := by
  unfold D Decay.PoleGroup.factor
  split <;> simp

variable [Algebra ℚ R] (M B ρ ℓ p E q : R)

def piece (m r n j : ℕ) : R⟦X⟧ :=
  coeff j (transpose R (projected (family M B ρ ℓ p E q) m r n))

theorem piece_regular (m r n j : ℕ) (hm : m ≤ 3) :
    Decay.Regular (D M B m ^ (3 * max (2*r) n + n + 1)) (piece M B ρ ℓ p E q m r n j) := by
  apply slice_regular
  rw [Polynomial.map_pow, D_map]
  exact all_orders _ _ _ (at_base _ _ _ _ _ _ _) _ _ _ hm

theorem piece_zero (m r n j : ℕ) (hj : n < j) :
    piece M B ρ ℓ p E q m r n j = 0 := by
  ext1 y
  rw [piece, coeff_transpose, projected, output, coeff_mk, coeff_transpose, map_zero]
  exact cap_test ((valid_family _ _ _ _ _ _ _).log (graded_constant _) y n) m r j hj

end Turns.Reversal.ProjectionMoments.Pole.Explicit
