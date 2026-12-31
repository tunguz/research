import Turns.ReversalStraightGrowthRows

/-! # Unnormalized determinants in the windows at infinity -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open MvPolynomial Tensor

def raw (K : Type*) [CommRing K] (m N : ℕ) : Ring K :=
  let i := axis K m N
  let h := fun j => rawH (data K) (i j) (C (Y K))
  let f := fun j => rawF (data K) (i j) (C (Y K))
  let c := fun j k => rawPair (data K) (i j) (i k) (C (Y K))
  tri (h 0) (h 1) (h 2) (f 0-h 0) (f 1-h 1) (f 2-h 2)
    (-(c 0 1)) (-(c 1 2)) (-(c 2 0))

def factorAt (K : Type*) [CommRing K] (m : ℕ) (j : Fin 3) : Ring K :=
  if j.val < m then 1-C (Y K)+C (Y K)*X (vi j) else 1

def ground (K : Type*) [CommRing K] (m : ℕ) : Ring K :=
  factorAt K m 0 * factorAt K m 1 * factorAt K m 2

end Turns.Reversal.Straight.Infinity.Jet
