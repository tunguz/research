import Turns.ReversalSharedSym
import Turns.ReversalFirstShort

/-! # Adaptive signed-integer checks for short shared table rows -/
noncomputable section
namespace Turns.Reversal.Shared.Packing.Short
open Ux (Mon)

def sample (q w k : ℕ) : ℤ :=
  ((Ub.raw k).map fun m => shift w (idx q m.e m.r (edeg k m) m.i) m.c).sum

def check (q w k : ℕ) : Bool :=
  rootSym q w k == sample q w k

def shape (k : ℕ) (m : Mon) : Bool :=
  decide (m.e ≤ 2*k+4) && decide (m.r ≤ 2*k+4) && decide (edeg k m ≤ 2*k+4) &&
  decide (2*m.i ≤ 2*k+4)

def mass (p : List Mon) : ℤ := (p.map fun m => |m.c|).sum

def shapeOK (q w k : ℕ) : Bool :=
  (Ub.raw k).all (shape k) && decide (2*k+4 < q) &&
    decide ((24:ℤ)^(2*k+4) + 24^(2*k+4) + mass (Ub.raw k) < radix w)

end Turns.Reversal.Shared.Packing.Short
