import Turns.ReversalMixedCandidateMoment
import Turns.ReversalProjectionRows
import Turns.ReversalMixedCandidateProjection
import Turns.ReversalMixedCandidateDiagonal
import Turns.ReversalProjectionMomentsHomogeneous

/-!
# Collapsing the candidate variable and the grading variable

A coefficient of the diagonal map is always a finite antidiagonal sum.
No power-series variable will be evaluated at one.
-/
noncomputable section
namespace Turns.ReversalMixed.CandidateFactors
open PowerSeries Reversal.ProjectionMoments Reversal.ProjectionMoments.Pole
open Projection.Jet Turns.RepeatDegree Finset

variable {R : Type*} [CommRing R]

def movePhase (R : Type*) [CommRing R] : First (R⟦X⟧) →+* First R :=
  (diag (Phases R)).comp (PowerSeries.map (Pole.lift R))

theorem phase_coeff (f : First R⟦X⟧) (n : ℕ) :
    coeff n (movePhase R f) =
      ∑ i ∈ antidiagonal n, coeff i.1 (Pole.lift R (coeff i.2 f)) := by
  simp only [movePhase, RingHom.comp_apply, diag_coeff, coeff_map]

theorem phase_lift (f : Phases R⟦X⟧⟦X⟧) :
    movePhase R (Pole.lift R⟦X⟧ f) = Pole.lift R (pm (diag R) f) := by
  ext1 n
  ext e
  rw [phase_coeff, coeff_lift, pm, AddMonoidAlgebra.coeff_mapRingHom, diag_coeff]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_lift]

theorem phase_φ :
    (PowerSeries.map (movePhase R)).comp (φ R⟦X⟧) = (φ R).comp (pm (diag R)) := by
  apply RingHom.ext
  intro f
  rw [RingHom.comp_apply, φ, RingHom.comp_apply, map_C, phase_lift]
  rfl

theorem phase_graded (A : Input R⟦X⟧⟦X⟧) :
    PowerSeries.map (movePhase R) (graded A) = graded (change (diag R) A) := by
  have hx : movePhase R X = X := by rw [movePhase, RingHom.comp_apply, map_X, diag_X]
  rw [graded, value_map, phase_φ, value_pm, map_X, map_C, hx]
  rfl

theorem phase_log [Algebra ℚ R] (A : Input R⟦X⟧⟦X⟧) :
    PowerSeries.map (movePhase R) (logOf (graded A)) = logOf (graded (change (diag R) A)) := by
  rw [← log_map _ _ (graded_constant _), phase_graded]

open Pole.Explicit Projection.Mixed

def combine (R : Type*) [CommRing R] : PowerSeries (Explicit.A R⟦X⟧) →+* PowerSeries (Explicit.A R) :=
  (diag _).comp (sm (rot R))

def reduceInput (F : Input (PowerSeries (Explicit.A R⟦X⟧))) := change (combine R) F

theorem reduce_log [Algebra ℚ R] (F : Input (PowerSeries (Explicit.A R⟦X⟧))) :
    logOf (graded (reduceInput F)) =
      PowerSeries.map (movePhase (Explicit.A R))
        (twice (pm (rot R)) (logOf (graded F))) := by
  have he : reduceInput F = change (diag _) (change (sm (rot R)) F) := rfl
  rw [he, ← phase_log, ← graded_map, log_map _ _ (graded_constant F)]

theorem reduce_projected [Algebra ℚ R] (F : Input (PowerSeries (Explicit.A R⟦X⟧)))
    (m r n j : ℕ) :
    slice j (Pole.projected (reduceInput F) m r n) =
      ∑ i ∈ antidiagonal n, slice i.1 (slice j (Pole.projected F m r i.2)) := by
  ext1 y
  simp only [slice_coeff, Pole.projected, output, coeff_mk, coeff_transpose, map_sum]
  rw [reduce_log, coeff_map, phase_coeff]
  simp only [twice, sm, coeff_map, map_sum, rot_test]

theorem combine_X : combine R X = X := by
  rw [combine, RingHom.comp_apply, sm, map_X, diag_X]

def incl (R : Type*) [CommRing R] : R⟦X⟧ →+* PowerSeries (Explicit.A R) :=
  PowerSeries.map (C.comp C)

theorem combine_val (u : R⟦X⟧) : combine R (val u) = incl R u := by
  rw [combine, RingHom.comp_apply, sm, Explicit.val, map_C, diag_C, rot_CCf]
  rfl

variable (B p q E : R⟦X⟧) (ρ ℓ : R) (j : Bool) (k h : R⟦X⟧)

def candidate : Input (PowerSeries (Explicit.A R)) :=
  reduceInput (family 1 B (C ρ) (C ℓ) p E q)

theorem candidate_law
    (hb : Branch j k (C ρ*X) (X*p) (X*q) B) (he : 2*(X*E) = k*(k-1)) (hh : 2*h = 1) :
    Law (candidate B p q E ρ ℓ) X j (incl R k) (incl R h) := by
  have hi : incl R X = X := PowerSeries.map_X _
  obtain ⟨hp,hq,hB⟩ := hb
  have hp' := congrArg (incl R) hp
  have hq' := congrArg (incl R) hq
  have hB' := congrArg (incl R) hB
  have he' := congrArg (incl R) he
  have hh' := congrArg (incl R) hh
  simp only [map_mul, map_sub, map_add, map_neg, map_one, map_ofNat, apply_ite (incl R),
    hi] at hp' hq' hB' he' hh'
  constructor
  · simp only [candidate, reduceInput, change, family, map_mul, combine_X, combine_val]
    exact ⟨hp',hq',hB'⟩
  · simp only [candidate, reduceInput, change, family, combine_val]
    exact he'
  · exact hh'
  · simp only [candidate, reduceInput, change, family, combine_val, map_one]

theorem branch_piece [Algebra ℚ R]
    (hb : Branch j k (C ρ*X) (X*p) (X*q) B) (he : 2*(X*E) = k*(k-1)) (hh : 2*h = 1)
    (hk : constantCoeff k = 1) (m n r a : ℕ) (hm : 1 ≤ m) (hm3 : m ≤ 3) :
    Poly (∑ i ∈ antidiagonal n, slice i.1 (piece 1 B (C ρ) (C ℓ) p E q m r i.2 a)) := by
  have L := candidate_law B p q E ρ ℓ j k h hb he hh
  have hk' : constantCoeff (incl R k) = 1 := by
    rw [incl, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hk, map_one]
  change Poly (∑ i ∈ antidiagonal n, slice i.1
    (slice a (Pole.projected (family 1 B (C ρ) (C ℓ) p E q) m r i.2)))
  rw [← reduce_projected]
  apply Poly.slice
  apply branch_projected L hk' _ _ _ _ _ _ hm hm3
  all_goals simp only [candidate, reduceInput, change, family, map_mul,
    combine_X, constantCoeff_X, mul_zero]

end Turns.ReversalMixed.CandidateFactors
