import Turns.ReversalStraightTaylorEmbedScalar

/-! # Images of the raw one-axis and crossed factors -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open PowerSeries ProjectionMoments ProjectionMoments.Pole ProjectionMoments.Input.Formula
open Tensor
variable {K : Type*} [CommRing K]

theorem embedX0 : embedJet K (MvPolynomial.X 0) = embedParam K 0 * C X :=
  embedJet_X K 0
theorem embedX1 : embedJet K (MvPolynomial.X 1) = embedParam K 1 * C X :=
  embedJet_X K 1
theorem embedX2 : embedJet K (MvPolynomial.X 2) = embedParam K 2 * C X :=
  embedJet_X K 2
theorem embedX3 : embedJet K (MvPolynomial.X 3) = embedParam K 3 :=
  embedJet_X K 3
theorem embedX4 : embedJet K (MvPolynomial.X 4) = embedParam K 4 * C X :=
  embedJet_X K 4
theorem embedX5 : embedJet K (MvPolynomial.X 5) = C X :=
  embedJet_X K 5
theorem embedX6 : embedJet K (MvPolynomial.X 6) = embedA0 K :=
  embedJet_X K 6

theorem embed_const (x : PowerSeries (EmbedA K)) :
    φ (EmbedA K) (ProjectionMoments.const x) = embedSc K x := rfl

theorem embedAxisW (N : ℕ) (j : Fin 3) :
    embedJet K (axis K 3 N j).w = φ (EmbedA K) ((embedInput K).w j) := by
  have he : (axis K 3 N j).w = 1 + (data K).a - MvPolynomial.X (vi j) := by
    rw [axis,ite_eq_left j.isLt]
  rw [he,Input.w,map_sub,map_add,map_one,map_sub,embed_const,map_add,map_one,
    embedAlpha,embedV,embedJet_X K (vi j),embedVars_vi]
  change 1 + embedJet K (MvPolynomial.X 5 * MvPolynomial.X 6) - _ = _
  rw [map_mul,embedX5,embedX6,mul_comm]

theorem embedAxisZ (N : ℕ) (j : Fin 3) :
    embedJet K (axis K 3 N j).z = φ (EmbedA K) (W j) := by
  have he : (axis K 3 N j).z = MvPolynomial.X (zi j) := by
    rw [axis,ite_eq_left j.isLt]
  rw [he,embedJet_X,embedVars_zi,embedW]

theorem embedPhase (N : ℕ) (j : Fin 3) :
    embedJet K (Tensor.phase (axis K 3 N j)) = φ (EmbedA K) ((embedInput K).S j) := by
  simp only [Tensor.phase,Input.S,map_mul,map_pow,map_sub,map_ofNat,embedAxisW,embedAxisZ,embed_const]

theorem embedRawH (N : ℕ) (j : Fin 3) :
    embedJet K (rawH (data K) (axis K 3 N j) (MvPolynomial.C (Y K))) =
      Input.Formula.H (embedInput K) (φ (EmbedA K)) X (C X) j := by
  simp only [rawH,data,Input.Formula.H,Input.Formula.L,map_mul,map_pow,map_sub,map_add,map_ofNat,
    map_one,embedJet_Y,embedAxisW,embedPhase,embed_const,embedM,embedP,embedE,embedRho,
    embedX0,embedX1,embedX5]
  ring

theorem embedRawF (N : ℕ) (j : Fin 3) :
    embedJet K (rawF (data K) (axis K 3 N j) (MvPolynomial.C (Y K))) =
      Input.Formula.F (embedInput K) (φ (EmbedA K)) X (C X) j := by
  simp only [rawF,data,Input.Formula.F,Input.Formula.L,map_mul,map_pow,map_sub,map_add,map_ofNat,
    map_one,embedJet_Y,embedAxisW,embedPhase,embed_const,embedM,embedP,embedE,embedRho,embedL,
    embedQ,embedB,embedX0,embedX1,embedX2,embedX3,embedX4,embedX5]
  ring

theorem embedRawPair (N : ℕ) (i j : Fin 3) :
    embedJet K (rawPair (data K) (axis K 3 N i) (axis K 3 N j) (MvPolynomial.C (Y K))) =
      Input.Formula.pairTerm (embedInput K) (φ (EmbedA K)) X (C X) i j := by
  simp only [rawPair,data,Input.Formula.pairTerm,Input.pair,map_mul,map_pow,map_sub,map_one,
    embedJet_Y,embedAxisW,embedAxisZ,embed_const,embedE,embedAlpha,embedX1,embedX5,embedX6]
  ring

end Turns.Reversal.Straight.Infinity.Jet
