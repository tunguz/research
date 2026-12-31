import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Combining the two ray signs in the cyclic family

In §5 of `research/directional_turns/cyclic.md`, deleting the diagonal
straight contribution leaves a matrix independent of the two ray signs.
`det_compress` factors out those straight contributions and removes the
sign indices. `det_two_states` and `runs_eq` give the normalized two-state
form over a field, for instance the field of rational functions in the phases
and length variable. `seriesV_mul` computes the formal expansion in δ over
any commutative ring, with no divisions.
-/

namespace Turns.CyclicRays

open Matrix

variable {K ι : Type*} [Field K]

/-- The product of the two straight factors on an axis. -/
def denom (r Z X : K) : K := 1 - r * Z + r ^ 2 * X

/-- The sum of the two oriented run factors. -/
def L (r Z X : K) : K := (Z - 2 * r * X) / denom r Z X

theorem denom_pair (r p q : K) :
    denom r (p + q) (p * q) = (1 - r * p) * (1 - r * q) := by
  unfold denom
  ring

theorem L_pair (r p q : K) (h : denom r (p + q) (p * q) ≠ 0) :
    p / (1 - r * p) + q / (1 - r * q) = L r (p + q) (p * q) := by
  rw [denom_pair, mul_ne_zero_iff] at h
  rw [L, denom_pair, div_add_div _ _ h.1 h.2]
  congr 1
  ring

section Compression

variable [DecidableEq ι] [Fintype ι]

/-- A straight contribution only on identical signed rays, plus a matrix independent
of both signs. The index `ι` includes the state label when one is present. -/
def transfer (r : ι → K) (M : Matrix ι ι K) : Matrix (ι × Bool) (ι × Bool) K :=
  Matrix.of fun u v => (if u = v then r u.1 else 0) + M u.1 v.1

private def run (w : ι × Bool → K) (r : ι → K) (M : Matrix ι ι K) :
    Matrix (ι × Bool) ι K :=
  Matrix.of fun u j => w u / (1 - r u.1 * w u) * M u.1 j

private def proj : Matrix ι (ι × Bool) K :=
  Matrix.of fun i u => if i = u.1 then 1 else 0

/-- Removing the straight factors and commuting the two rectangular matrices in the
determinant replaces each pair of rays by the sum of their run factors. -/
theorem det_compress (w : ι × Bool → K) (r : ι → K) (M : Matrix ι ι K)
    (h : ∀ i, denom (r i) (w (i, true) + w (i, false)) (w (i, true) * w (i, false)) ≠ 0) :
    det (1 - diagonal w * transfer r M) =
      (∏ i, denom (r i) (w (i, true) + w (i, false)) (w (i, true) * w (i, false))) *
        det (1 - diagonal (fun i => L (r i) (w (i, true) + w (i, false))
          (w (i, true) * w (i, false))) * M) := by
  have hw (u : ι × Bool) : 1 - r u.1 * w u ≠ 0 := by
    rcases u with ⟨i, b⟩
    have hi := h i
    rw [denom_pair, mul_ne_zero_iff] at hi
    cases b
    · exact hi.2
    · exact hi.1
  have fac : 1 - diagonal w * transfer r M =
      diagonal (fun u : ι × Bool => 1 - r u.1 * w u) * (1 - run w r M * proj) := by
    ext u v
    rw [Matrix.sub_apply, diagonal_mul, diagonal_mul, Matrix.sub_apply, Matrix.mul_apply]
    simp [transfer, run, proj, Matrix.one_apply]
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ (hw u)]
    split <;> ring
  have hp : proj * run w r M = diagonal (fun i => L (r i) (w (i, true) + w (i, false))
      (w (i, true) * w (i, false))) * M := by
    ext i j
    rw [diagonal_mul, ← L_pair _ _ _ (h i), Matrix.mul_apply, Fintype.sum_prod_type]
    simp [proj, run, add_mul]
  rw [fac, det_mul, det_diagonal, det_one_sub_mul_comm, hp, Fintype.prod_prod_type]
  simp [denom_pair]

end Compression

/-- The active-state run after removing its constant part. -/
def G (Z X : K) : K := (1 - X) / (1 - Z + X)

/-- The slow-state run in terms of τ = 1 - X and Δ = 1 - Z + X. -/
def V (δ Z X : K) : K :=
  ((δ - 1) * (1 - X) - (1 + δ) * (1 - Z + X)) / ((1 - δ) * denom δ Z X)

theorem G_eq (Z X : K) (h : denom 1 Z X ≠ 0) : 1 + L 1 Z X = G Z X := by
  simp only [L, G, denom, one_mul, one_pow] at *
  field_simp
  ring

theorem V_eq (δ Z X : K) (hδ : δ ≠ 1) (h : denom δ Z X ≠ 0) :
    L δ Z X - 2 / (1 - δ) = V δ Z X := by
  have : 1 - δ ≠ 0 := sub_ne_zero_of_ne hδ.symm
  unfold L V
  field_simp
  unfold denom
  ring

theorem V_zero (Z X : K) : V 0 Z X = Z - 2 := by
  rw [← V_eq _ _ _ zero_ne_one (by simp [denom])]
  simp [L, denom]

theorem denom_split (δ Z X : K) :
    denom δ Z X = (1 - δ) * (1 - δ * X) + δ * (1 - Z + X) := by
  unfold denom
  ring

/-- Phase sum on an axis. -/
def Z (t z : K) : K := t * (z + z⁻¹)

/-- The straight weights in state-first ordering. -/
def straight (δ : K) : ι ⊕ ι → K := Sum.elim (fun _ => 1) (fun _ => δ)

/-- Phase weight for a signed axis in either state. -/
def weight (t : K) (z : ι → K) (u : (ι ⊕ ι) × Bool) : K :=
  let a := Sum.elim z z u.1
  t * (if u.2 then a else a⁻¹)

section TwoStates

variable [DecidableEq ι]

/-- The compressed diagonal in state-first ordering. -/
def runs (δ X : K) (z : ι → K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks (diagonal fun i => L 1 (z i) X) 0 0 (diagonal fun i => L δ (z i) X)

/-- Decomposition into the constant matrix U₀ and the residual diagonal. -/
theorem runs_eq (δ X : K) (z : ι → K) (hδ : δ ≠ 1)
    (h₁ : ∀ i, denom 1 (z i) X ≠ 0) (h₂ : ∀ i, denom δ (z i) X ≠ 0) :
    runs δ X z =
      fromBlocks (-(1 : Matrix ι ι K)) 0 0 ((2 / (1 - δ)) • (1 : Matrix ι ι K)) +
      fromBlocks (diagonal fun i => G (z i) X) 0 0 (diagonal fun i => V δ (z i) X) := by
  have G' (i : ι) : G (z i) X = 1 + L 1 (z i) X := (G_eq _ _ (h₁ i)).symm
  have V' (i : ι) : V δ (z i) X = L δ (z i) X - 2 / (1 - δ) := (V_eq _ _ _ hδ (h₂ i)).symm
  have neg : -(1 : Matrix ι ι K) = diagonal (fun _ => -1) := by
    rw [← Matrix.diagonal_neg, Matrix.diagonal_one]
  simp only [runs, neg, smul_one_eq_diagonal, fromBlocks_add, diagonal_add,
    G', V', neg_add_cancel_left, add_sub_cancel, zero_add]

variable [Fintype ι]

/-- With the phase weights `t zᵢ` and `t / zᵢ`, each pair has product `t²`.
For three axes this reduces a twelve-dimensional determinant to dimension six. -/
theorem det_two_states (t δ : K) (z : ι → K) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
    (hz : ∀ i, z i ≠ 0)
    (h₁ : ∀ i, denom 1 (Z t (z i)) (t ^ 2) ≠ 0)
    (h₂ : ∀ i, denom δ (Z t (z i)) (t ^ 2) ≠ 0) :
    det (1 - diagonal (weight t z) * transfer (straight δ) M) =
      ((∏ i, denom 1 (Z t (z i)) (t ^ 2)) * (∏ i, denom δ (Z t (z i)) (t ^ 2))) *
        det (1 - runs δ (t ^ 2) (fun i => Z t (z i)) * M) := by
  have hsum (i : ι ⊕ ι) :
      weight t z (i, true) + weight t z (i, false) = Z t (Sum.elim z z i) := by
    simp [weight, Z, mul_add]
  have hprod (i : ι ⊕ ι) : weight t z (i, true) * weight t z (i, false) = t ^ 2 := by
    have hi : Sum.elim z z i ≠ 0 := by cases i <;> apply hz
    simp [weight, mul_mul_mul_comm t _ t, mul_inv_cancel₀ hi, sq]
  rw [det_compress]
  · simp only [hsum, hprod, Fintype.prod_sum_type, straight, Sum.elim_inl, Sum.elim_inr,
      runs, fromBlocks_diagonal]
    congr 4
    funext i
    cases i <;> rfl
  · intro i
    rw [hsum, hprod]
    cases i
    · apply h₁
    · apply h₂

end TwoStates

noncomputable section Series

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The power sums for a pair with sum z and product x. -/
def pairPower (z x : R) : ℕ → R
  | 0 => 2
  | 1 => z
  | n + 2 => z * pairPower z x (n + 1) - x * pairPower z x n

theorem pairPower_eq (p q : R) (n : ℕ) :
    pairPower (p + q) (p * q) n = p ^ n + q ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pairPower, one_add_one_eq_two]
  | one => simp [pairPower]
  | more n h₀ h₁ =>
    rw [pairPower, h₀, h₁]
    ring

private def seriesL (z x : R) : R⟦X⟧ := mk fun n => pairPower z x (n + 1)

private theorem seriesL_mul (z x : R) :
    seriesL z x * (1 - C z * X + C x * X ^ 2) = C z - C (2 * x) * X := by
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc]
  apply PowerSeries.ext
  rintro (_ | _ | n)
  · simp [seriesL, coeff_zero_eq_constantCoeff, pairPower]
  · simp [seriesL, coeff_succ_mul_X, coeff_mul_X_pow', coeff_mul_C, coeff_C, pairPower]
    ring
  · rw [map_add, map_sub, map_sub, coeff_succ_mul_X, coeff_mul_X_pow _ 2 n,
      coeff_succ_mul_X, coeff_mul_C, coeff_mul_C, coeff_C, coeff_C]
    simp only [seriesL, coeff_mk, Nat.succ_ne_zero, ite_false]
    rw [pairPower]
    ring

/-- At every fixed δ-degree, the coefficient of V is an integral polynomial in τ and Δ. -/
def coeffV (τ Δ : R) (n : ℕ) : R := pairPower (2 - τ - Δ) (1 - τ) (n + 1) - 2

/-- Equivalently, every coefficient lies in the subring generated by τ and Δ. -/
theorem coeffV_mem (τ Δ : R) (n : ℕ) :
    coeffV τ Δ n ∈ Subring.closure ({τ, Δ} : Set R) := by
  let S := Subring.closure ({τ, Δ} : Set R)
  have ht : τ ∈ S := Subring.subset_closure (by simp)
  have hd : Δ ∈ S := Subring.subset_closure (by simp)
  have h₂ : (2 : R) ∈ S := by
    rw [← one_add_one_eq_two]
    exact S.add_mem S.one_mem S.one_mem
  have hz := S.sub_mem (S.sub_mem h₂ ht) hd
  have hx := S.sub_mem S.one_mem ht
  have hp (m : ℕ) : pairPower (2 - τ - Δ) (1 - τ) m ∈ S := by
    induction m using Nat.twoStepInduction with
    | zero => exact h₂
    | one => exact hz
    | more m hm hn =>
      rw [pairPower]
      exact S.sub_mem (S.mul_mem hz hn) (S.mul_mem hx hm)
  exact S.sub_mem (hp (n + 1)) h₂

theorem coeffV_pair (p q : R) (n : ℕ) :
    coeffV (1 - p * q) (1 - (p + q) + p * q) n = p ^ (n + 1) + q ^ (n + 1) - 2 := by
  unfold coeffV
  rw [show 2 - (1 - p*q) - (1 - (p+q) + p*q) = p + q by ring, sub_sub_cancel,
    pairPower_eq]

/-- Here `PowerSeries.X` denotes δ. The squared length variable of the note is `1 - τ`,
and the phase sum is `2 - τ - Δ`. Multiplication by the denominator recovers
the numerator of `V`. -/
theorem seriesV_mul (τ Δ : R) :
    mk (coeffV τ Δ) * ((1 - X) * (1 - C (2 - τ - Δ) * X + C (1 - τ) * X ^ 2)) =
      (X - 1) * C τ - (1 + X) * C Δ := by
  have he : mk (coeffV τ Δ) = seriesL (2 - τ - Δ) (1 - τ) - mk 1 * C 2 := by
    apply PowerSeries.ext
    intro n
    simp only [map_sub, coeff_mul_C, seriesL, coeff_mk, Pi.one_apply, one_mul, coeffV]
  rw [he, sub_mul, mul_left_comm, seriesL_mul, ← mul_assoc (mk 1 * C 2),
    mul_right_comm (mk 1), mk_one_mul_one_sub_eq_one]
  simp only [map_sub, map_one, map_ofNat, map_mul]
  ring

/-- The denominator has constant term one. Hence the recurrence determines every
coefficient, even when the coefficient ring has zero divisors. -/
theorem coeffV_eq (τ Δ : R) (f : R⟦X⟧)
    (h : f * ((1 - X) * (1 - C (2 - τ - Δ) * X + C (1 - τ) * X ^ 2)) =
      (X - 1) * C τ - (1 + X) * C Δ) (n : ℕ) : coeff n f = coeffV τ Δ n := by
  have hu : IsUnit ((1 - X) * (1 - C (2 - τ - Δ) * X + C (1 - τ) * X ^ 2)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  rw [hu.mul_right_cancel (h.trans (seriesV_mul τ Δ).symm), coeff_mk]

end Series

end Turns.CyclicRays
