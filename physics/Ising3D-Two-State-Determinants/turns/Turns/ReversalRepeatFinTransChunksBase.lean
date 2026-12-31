import Turns.ReversalRepeatFinTransCalc

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans

def checkpoint (w : ℕ) (src : List (ℕ × ℕ)) (xs : List ℕ) : Bool :=
  xs.all (Finite.decode legal) && clear (collect ((xs.map (Finite.decode output)) :: image w 1 (Finite.traceRows src)))

end Turns.Reversal.Poles.Secondary.Trans
