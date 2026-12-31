import Turns.ReversalProjectionMomentsDegreeZero

/-!
# Splitting off a factor supported on the positive phase cone

A formal factor with no negative phase powers contributes nothing to an
active moment of the logarithm. If the other factor is polynomial in Y and
becomes one at parameter degree zero, its logarithm gives a polynomial in Y
in each degree separately, with no uniform degree assumption.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateSupport

open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole
  RepeatDegree

variable {R : Type*} [CommRing R]

def Positive (F : Double R) : Prop := ∀ y n, Bounded (coeff n (coeff y F)) 0

namespace Positive
variable {F G : Double R}

theorem add (hf : Positive F) (hg : Positive G) : Positive (F + G) := by
  intro y n
  rw [map_add, map_add]
  exact (hf y n).add (hg y n)

theorem neg (hf : Positive F) : Positive (-F) := by
  intro y n
  rw [map_neg, map_neg]
  exact (hf y n).neg

theorem sub (hf : Positive F) (hg : Positive G) : Positive (F - G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Positive F) (hg : Positive G) : Positive (F * G) := by
  intro y n
  rw [coeff_mul, map_sum]
  refine bounded_sum (fun i _ => ?_)
  rw [coeff_mul]
  exact bounded_sum fun j _ => (hf i.1 j.1).mul (hg i.2 j.2)

theorem map {P : Phases R⟦X⟧} (h : Bounded P 0) : Positive (φ R P) := by
  intro y n
  rw [φ, RingHom.comp_apply, coeff_C]
  split
  · exact lift_bounded h n
  · rw [map_zero]
    exact bounded_zero

theorem scalar (a : R⟦X⟧) : Positive (Input.Formula.scalar (φ R) a) :=
  map (cc a)

theorem phase (i : Fin 3) : Positive (φ R (V i)) := map (vc i)

theorem one : Positive (1 : Double R) := by
  simpa using scalar (1 : R⟦X⟧)

theorem X : Positive (PowerSeries.X : Double R) := by
  intro y n
  rw [coeff_X]
  split
  · rw [coeff_one]
    split
    · exact bounded_one
    · exact bounded_zero
  · rw [map_zero]
    exact bounded_zero

theorem pow (hf : Positive F) (j : ℕ) : Positive (F^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one
  | succ j ih => rw [pow_succ]; exact ih.mul hf

theorem log [Algebra ℚ R] (hf : Positive F) (hc : constantCoeff F = 1) :
    Positive (logOf F) := by
  intro y n
  have h := Axis.coeff_log_complement (1-F) (by simp [hc]) y
  rw [sub_sub_cancel] at h
  rw [h, map_sum]
  refine bounded_sum fun i _ => ?_
  rw [PowerSeries.algebraMap_apply, coeff_C_mul]
  exact (bounded_single _ _ (by decide)).mul (((one.sub hf).pow i) y n)

theorem output_zero {F : Double R⟦X⟧} (hf : Positive F) (m r n : ℕ)
    (hm : 1 ≤ m) (hm3 : m ≤ 3) : output m r (coeff n (transpose _ F)) = 0 := by
  ext1 y
  rw [output, coeff_mk, coeff_transpose, map_zero]
  change coeff r (active (omegaSeries R) (xi R) _ m) = _
  rw [active_vanish _ _ (fun e he => by simp [xi_eq, not_lt_of_ge he])
    (hf y n) hm hm3, map_zero]

end Positive

theorem log_split [Algebra ℚ R] {F G : Double R⟦X⟧} (hF : Positive F)
    (hcF : constantCoeff F = 1) (hG : Poly G) (hcG : constantCoeff G = 1)
    (hrG : PowerSeries.map constantCoeff G = 1)
    (m r n : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (output m r (coeff n (transpose _ (logOf (F*G))))) := by
  rw [Axis.logOf_mul _ _ hcF hcG, map_add, map_add, output_add,
    (hF.log hcF).output_zero m r n hm hm3, zero_add]
  apply Poly.output
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, transpose_constant, ← log_map _ _ hcG, hrG]
    have h : logOf (1 : PS R) = 0 := by
      have h₁ := Axis.logOf_mul (1 : PS R) 1 (map_one _) (map_one _)
      rw [one_mul, eq_comm, add_eq_left] at h₁
      exact h₁
    rw [h]
    exact Poly.zero
  | succ n =>
    simpa only [one_pow, mul_one] using positive_log hcG hrG hG (Nat.succ_pos n)

end Turns.ReversalMixed.CandidateSupport
