import Turns.ReversalStraightSubstituteFactor

/-! # Projection of the genuine logarithm on the radial face -/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [Field K]

theorem datum_phase (k t : ℕ) (i : Fin 3) :
    (1-(datum K k t).v i)*(datum K k t).z i = 1 := by
  rw [datum,sub_sub_cancel,ProjectionMoments.VW]

theorem datum_cutoff (k t : ℕ) (i : Fin 3) :
    (datum K k t).cutoff i =
      if i.val < k then C (1 - (ProjectionMoments.V i : Coeff K)^t) else 1 := by
  have hu (x : Coeff K) : (1-x)*(∑ i ∈ range t, x^i) = 1-x^t := by
    rw [← neg_sub,neg_mul,mul_geom_sum,neg_sub]
  simp only [Data.cutoff,datum,decide_eq_true_eq]
  rw [← embed_eq,← embed_eq,← map_mul,hu,embed_eq]

theorem datum_choice (k t : ℕ) (i : Fin 3) :
    (datum K k t).choice i =
      if i.val < k then some (ProjectionMoments.W i : Coeff K) else none := by
  simp [Data.choice,datum]

def frozenRow (K : Type*) [Field K] (k : ℕ) : Rep (Coeff K) :=
  Frozen.frozen (ProjectionMoments.const (LaurentPolynomial.T 1))
    (if 0 < k then some (ProjectionMoments.W 0) else none)
    (if 1 < k then some (ProjectionMoments.W 1) else none)
    (if 2 < k then some (ProjectionMoments.W 2) else none)

def truncScalar (K : Type*) [Field K] (k t : ℕ) : Rep (Coeff K) :=
  ∏ i : Fin 3, if i.val < k then C (1 - ProjectionMoments.V i ^ t) else 1

theorem freeze_raw {n : ℕ} (k t : ℕ) (hn : 0 < n) :
    freeze (Coeff K) (raw K k n t) =
    logSum n (logWeight K) (truncScalar K k t * frozenRow K k) := by
  rw [raw,freeze_logSum,Data.freeze_det _ _ hn (datum_phase k t)]
  simp only [datum_cutoff,datum_choice]
  rfl

theorem raw_zero {n : ℕ} (k t : ℕ) (hn : 0 < n) {s : Deg} (hs : s.1 5 = 0) :
    (raw K k n t).coeff s =
      (logSum n (logWeight K) (truncScalar K k t * frozenRow K k)).coeff s := by
  rw [←freeze_raw k t hn,freeze_coeff,ite_eq_left hs]

end Turns.Reversal.Straight.Mark.Projection
