import Turns.ReversalStraightTaylorInactive
import Turns.ReversalStraightFluxProject

/-!
# Summing the two exponents of a substituted axis

An inactive term with exponents `q 0` and `q 1` contributes to moment
`r` precisely when `q 0 ≤ r` and `q 1 = 2 * (r - q 0)`.  This
parametrizes the antidiagonal used for the inactive moment.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Change
open Finset MvPolynomial ProjectionMoments
open scoped LaurentPolynomial

abbrev Pair := Fin 2 →₀ ℕ
abbrev Pairs := Fin 3 → Pair

variable (K : Type*) [CommRing K]

def choices (m N : ℕ) (u : Index) (j : Fin 3) : Finset Pair :=
  if j.val < m then {0} else (inactivePoly K (u (vi j)) (u (zi j)) N).support

def factor (m N : ℕ) (u : Index) (j : Fin 3) (q : Pair) : K :=
  if j.val < m then 1 else (inactivePoly K (u (vi j)) (u (zi j)) N).coeff q

def readAxis (m : ℕ) (u : Index) (j : Fin 3) (r : ℕ) (q : Pair) : K :=
  if j.val < m then (Pole.weight m j ((u (vi j):ℤ) - u (zi j)) r : K)
  else if q 0 ≤ r ∧ q 1 = 2 * (r - q 0) then ((2 * (r - q 0)).choose (r - q 0) : K)
       else 0

def key (ij : ℕ × ℕ) : Pair := Finsupp.equivFunOnFinite.symm ![ij.1, 2*ij.2]

private theorem key_eq (q : Pair) (r : ℕ) (h : q 1 = 2*(r-q 0)) :
    key (q 0,r-q 0) = q := by
  apply Finsupp.ext
  intro i
  fin_cases i
  · rfl
  · exact h.symm

theorem sum_inactive (P : MvPolynomial (Fin 2) K) (r : ℕ) :
    (∑ q ∈ P.support, P.coeff q *
      (if q 0 ≤ r ∧ q 1 = 2*(r-q 0) then ((2*(r-q 0)).choose (r-q 0) : K) else 0)) =
    ∑ ij ∈ antidiagonal r, P.coeff (key ij) * ((2*ij.2).choose ij.2 : K) := by
  symm
  have eq (ij : ℕ × ℕ) (h : ij ∈ antidiagonal r) :
      (if key ij 0 ≤ r ∧ key ij 1 = 2*(r - key ij 0)
       then ((2*(r-key ij 0)).choose (r-key ij 0) : K) else 0) =
          ((2*ij.2).choose ij.2 : K) := by
    change (if ij.1 ≤ r ∧ 2*ij.2 = 2*(r-ij.1)
      then ((2*(r-ij.1)).choose (r-ij.1) : K) else 0) = _
    have := mem_antidiagonal.mp h
    rw [ite_eq_left (by omega), show r - ij.1 = ij.2 by omega]
  refine sum_bij_ne_zero (fun ij _ _ => key ij) ?_ ?_ ?_ ?_
  · intro ij _ h
    exact MvPolynomial.mem_support_iff.mpr (fun he => h (by rw [he,zero_mul]))
  · intro ij _ _ kl _ _ h
    have h₀ : ij.1 = kl.1 := DFunLike.congr_fun h 0
    have h₁ : 2*ij.2 = 2*kl.2 := DFunLike.congr_fun h 1
    exact Prod.ext h₀ (by omega)
  · intro q _ h
    split at h
    · rename_i hq
      refine ⟨(q 0,r-q 0),mem_antidiagonal.mpr (Nat.add_sub_of_le hq.1),?_,key_eq q r hq.2⟩
      rw [key_eq q r hq.2]
      exact h
    · simp at h
  · intro ij hij _
    rw [eq ij hij]

theorem sum_axis (m N : ℕ) (u : Index) (j : Fin 3) (r : ℕ) (hN : 2*r < N) :
    (∑ q ∈ choices K m N u j, factor K m N u j q * readAxis K m u j r q) =
      (Pole.weight m j ((u (vi j):ℤ) - u (zi j)) r : K) := by
  by_cases hj : j.val < m
  · simp [choices, factor, readAxis, hj]
  · simp only [choices, factor, readAxis, ite_eq_right hj]
    rw [sum_inactive, ← Pole.channel_coeff, Pole.channel, ite_eq_right hj]
    exact inactive_window K _ _ r N hN

end Turns.Reversal.Straight.Infinity.Jet.Change
