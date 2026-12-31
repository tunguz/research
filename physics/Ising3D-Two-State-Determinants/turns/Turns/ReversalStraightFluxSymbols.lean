import Turns.ReversalStraightFluxMap
import Turns.ReversalStraightFluxRing

/-! # Common free symbols for the two active and inactive inverses

The same evaluation reads all three geometric cutoffs at once. The
denominator and numerator polynomials are independent of the cutoff.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
namespace Flux
open Tensor MvPolynomial

def formula (K : Type*) [CommRing K] (m : ℕ) (j : Fin 3) : Ring K :=
  if j.val < m then ratio K * X (vi j) else X (wi j) * X 6 - (data K).a

def hand (K : Type*) [CommRing K] (_m : ℕ) : State (Free K) :=
  state (C : Ring K →+* Free K) (data K)

def freeAxis (K : Type*) [CommRing K] (m : ℕ) (j : Fin 3) : Site (Free K) :=
  if j.val < m then
    ⟨true, C (1+(data K).a-X (vi j)), 0, C (X (zi j)), C (ratio K)*X j⟩
  else
    ⟨false,C (X (wi j)*X 6),C (X (wi j)),X j,0⟩

def left (K : Type*) [CommRing K] (m : ℕ) : Free K :=
  let i := freeAxis K m
  Adjust.det (hand K m) (i 0) (i 1) (i 2) * C (ground K m)

def right (K : Type*) [CommRing K] (m : ℕ) : Free K :=
  det (hand K m) (freeAxis K m) (C (C (Y K)))

variable {K : Type*} [CommRing K]

theorem readAt_hand (m N : ℕ) :
    state (readAt (formula K m) N) (hand K m) = data K := by
  simp only [hand,state,readAt_C]

theorem readAt_site (m N : ℕ) (j : Fin 3) :
    site (readAt (formula K m) N) (freeAxis K m j) = axis K m N j := by
  by_cases h : j.val < m <;>
    simp only [freeAxis,axis,site,h,↓reduceIte,map_mul,readAt_C,readAt_X,formula,map_zero]

theorem readAt_left (m N : ℕ) :
    readAt (formula K m) N (left K m) = adjusted K m N * ground K m := by
  change readAt (formula K m) N (Adjust.det (hand K m) (freeAxis K m 0) (freeAxis K m 1) (freeAxis K m 2) * C (ground K m)) = _
  rw [map_mul,readAt_C,map_adjusted (readAt (formula K m) N) (hand K m) (freeAxis K m)]
  simp only [adjusted,readAt_hand,readAt_site]

theorem readAt_right (m N : ℕ) :
    readAt (formula K m) N (right K m) = raw K m N := by
  rw [right,map_raw (readAt (formula K m) N) (hand K m) (freeAxis K m)]
  simp only [readAt_C,readAt_site,readAt_hand]
  rfl

end Flux

end Turns.Reversal.Straight.Infinity.Jet
