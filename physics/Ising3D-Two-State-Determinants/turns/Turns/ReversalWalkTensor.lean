import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Turns.ReversalWalkCoords
import Mathlib.Algebra.CharP.Lemmas

/-!
# The two by two factors in the common-turn determinant

The identities in this file are polynomial over arbitrary commutative rings.
In particular the specialization to the straight product can be taken after
reduction, even when there is no chosen lift of the individual matrix entries.
-/

namespace Turns.ReversalTensor
open Matrix Walk

variable {R : Type*} [CommRing R]

def V (K : Mat R) (x : R) := (1 : Mat R) - x • (K*K)
def W (K : Mat R) (x z : R) := z • (1 : Mat R) - (2*x) • K
def L (K U : Mat R) (x z : R) := V K x - W K x z * U

/-- Scalar version of the factor, with invariants of K and U and the mixed trace. -/
def factor (α β u v y x z : R) :=
  1 + (2*α*u - 2*y - α^2 + 2*β) * x + β*(4*v - 2*y + β)*x^2 -
    (u + (β*u + α*(2*v-y))*x)*z + v*z^2

def delta (α β x : R) := 1 + (2*β - α^2)*x + β^2*x^2
def omega (α β x z : R) := z^2 - 2*α*x*z + 4*β*x^2

theorem detV (K : Mat R) (x : R) : (V K x).det = delta K.trace K.det x := by
  simp [V, delta, det_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem detW (K : Mat R) (x z : R) : (W K x z).det = omega K.trace K.det x z := by
  simp [W, omega, det_fin_two, trace_fin_two]
  ring

set_option maxHeartbeats 1800000 in
theorem detL (K U : Mat R) (x z : R) :
    (L K U x z).det =
      factor K.trace K.det U.trace U.det (K.adjugate * U).trace x z := by
  simp [L, W, V, factor, det_fin_two, trace_fin_two, adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  ring

/-- The three-axis tensor polynomial. -/
def tensor (F H Z : Fin 3 → R) (e Δ : R) :=
  F 0 * F 1 * F 2 +
  ((H 0 - F 0) * F 1 * F 2 + (H 1 - F 1) * F 2 * F 0 + (H 2 - F 2) * F 0 * F 1) -
  e * Δ * ((Z 0 - Z 1)^2 * F 2 + (Z 1 - Z 2)^2 * F 0 + (Z 2 - Z 0)^2 * F 1)

/-- The correction using two occurrences of each axis in the pair terms. -/
def corrected (K A B : Mat R) (x z : R) :=
  (L K A x z).det + 2*B.det*(W K x z).det

def matrixTensor (A B C : Mat R) (x : R) (Z : Fin 3 → R) :=
  tensor (fun j => (L (A-C) (A-B) x (Z j)).det)
    (fun j => corrected (A-C) A B x (Z j)) Z B.det (V (A-C) x).det

def alpha (p : Fin 9 → R) := p 0 - p 2
def beta (p : Fin 9 → R) := p 3 + p 5 - p 0*p 2 + p 7
def diff (p : Fin 9 → R) := p 3 + p 4 - p 0*p 1 + p 6
def xi (p : Fin 9 → R) := beta p + p 3 - p 5 - alpha p*p 1 + p 6 - p 8

def F (p : Fin 9 → R) (x z : R) :=
  factor (alpha p) (beta p) (p 0 - p 1) (diff p) (xi p) x z

def H (p : Fin 9 → R) (x z : R) :=
  factor (alpha p) (beta p) (p 0) (p 3) (beta p + p 3 - p 5) x z +
    2*p 4*omega (alpha p) (beta p) x z

def invariantTensor (p : Fin 9 → R) (x : R) (Z : Fin 3 → R) :=
  tensor (fun j => F p x (Z j)) (fun j => H p x (Z j)) Z (p 4) (delta (alpha p) (beta p) x)

/-- The map after imposing the reversal equation. -/
def restore (r : Fin 8 → R) : Fin 9 → R :=
  ![r 0, r 1, 2*r 2, r 3, r 4, 2*r 2^2, r 5, r 6, r 7]

def straight (a d t : R) := 1 - a*t + d*t^2

def straightProduct (a d : R) (p q : Fin 3 → R) :=
  ∏ i, straight a d (p i) * straight a d (q i)

def IsStraight (r : Fin 8 → R) : Prop :=
  r 1 = 0 ∧ r 4 = 0 ∧ r 5 = 0 ∧ r 7 = 0 ∧ r 6 = r 0*r 2 ∧
    (r 2 = 0 ∨ 4*r 3 = r 0^2 - 4*r 2^2)

theorem straight_factor {r : Fin 8 → R} (h : IsStraight r) (p q : R) :
    F (restore r) (p*q) (p+q) = straight (r 0) (r 3) p * straight (r 0) (r 3) q ∧
    H (restore r) (p*q) (p+q) = straight (r 0) (r 3) p * straight (r 0) (r 3) q := by
  rcases h with ⟨hb,he,hg,hi,hh,hcase⟩
  have eq : H (restore r) (p*q) (p+q) = F (restore r) (p*q) (p+q) := by
    simp [H, F, diff, xi, restore, hb, he, hg, hi]
  rw [eq, and_self]
  simp [F, factor, diff, xi, beta, alpha, restore, hb, he, hg, hi, hh, straight]
  rcases hcase with hz | hd
  · rw [hz]
    ring
  · linear_combination (p*q)^2 * r 2^2 * hd

theorem straight_tensor {r : Fin 8 → R} (h : IsStraight r)
    (x : R) (p q : Fin 3 → R) (hpq : ∀ j, p j*q j = x) :
    invariantTensor (restore r) x (p+q) = straightProduct (r 0) (r 3) p q := by
  have hh (i : Fin 3) := straight_factor h (p i) (q i)
  simp_rw [hpq] at hh
  have hb : restore r 4 = 0 := h.2.1
  simp only [invariantTensor, tensor, hb, zero_mul, sub_zero, Pi.add_apply, straightProduct,
    Fin.prod_univ_three, (hh _).1, (hh _).2, sub_self, add_zero]

open Reversal

theorem straight_tensor_three [CharP R 3] {r : Fin 8 → R}
    (h : (r 1 = 0 ∧ r 2 = 0 ∧ r 4 = 0 ∧ r 5 = 0 ∧ r 6 = 0 ∧ r 7 = 0) ∨
      (r 1 = 0 ∧ r 4 = 0 ∧ r 5 = 0 ∧ r 7 = 0 ∧ r 6 = r 0*r 2 ∧ r 3 = r 0^2 - r 2^2))
    (x : R) (p q : Fin 3 → R) (hpq : ∀ j, p j*q j = x) :
    invariantTensor (restore r) x (p+q) = straightProduct (r 0) (r 3) p q := by
  refine straight_tensor ?_ x p q hpq
  rcases h with ⟨hb, hr, he, hg, hh, hi⟩ | ⟨hb, he, hg, hi, hh, hd⟩
  · exact ⟨hb,he,hg,hi,by rw [hr, mul_zero, hh],Or.inl hr⟩
  · have h3 : (3 : R) = 0 := by simpa using CharP.cast_eq_zero R 3
    refine ⟨hb, he, hg, hi, hh, Or.inr ?_⟩
    linear_combination 4 * hd + (r 0)^2 * h3

private theorem mixed_A (A C : Mat R) :
    ((A-C).adjugate * A).trace = (A-C).det + A.det - C.det := by
  simp [trace_fin_two, det_fin_two, adjugate_fin_two, Fin.sum_univ_two,
    vecMul, dotProduct]
  ring

private theorem mixed_R (A B C : Mat R) :
    ((A-C).adjugate * (A-B)).trace =
      (A-C).det + A.det - C.det - (A-C).trace * B.trace + (A*B).trace - (B*C).trace := by
  simp [trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    vecMul, dotProduct]
  ring

private theorem det_diff (A B : Mat R) :
    (A-B).det = A.det + B.det - A.trace*B.trace + (A*B).trace := by
  simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem tensor_coords (A B C : Mat R) (x : R) (Z : Fin 3 → R) :
    matrixTensor A B C x Z = invariantTensor (coords A B C) x Z := by
  simp only [matrixTensor, invariantTensor, F, H, corrected, detL, detV, detW, mixed_A, mixed_R,
    trace_sub, det_diff]
  rfl

end Turns.ReversalTensor
