import Turns.ReversalStraightTaylorEmbedEntries

/-! # The all-active raw window is the graded quotient -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Input.Formula

theorem embedJet_raw (K : Type*) [CommRing K] (N : ℕ) :
    embedJet K (raw K 3 N) = graded (embedInput K) := by
  let D := embedInput K
  let f := φ (EmbedA K)
  let h := H D f X (C X)
  let b := F D f X (C X)
  let t := pairTerm D f X (C X)
  have ht := Tensor.tri_eq (h 0) (h 1) (h 2) (b 0) (b 1) (b 2)
    (t 0 1) (t 1 2) (t 2 0) 1 1 1
  simp only [one_mul] at ht
  simp only [raw,Tensor.tri,map_add,map_mul,map_sub,map_neg,map_ofNat,
    embedRawH,embedRawF,embedRawPair]
  exact ht

end Turns.Reversal.Straight.Infinity.Jet
