import Turns.ReversalStraightSubstituteRaw
import Turns.ReversalStraightSubstituteCutoff
import Turns.ReversalStraightSubstituteActive
import Turns.ReversalStraightSubstituteContract

/-!
# Fixed radial face of the common truncation

At zero radial degree the active inverse factors in the normalized
determinant can be removed after projection. At most three inverse
phases arise per logarithm factor, so no tail term can contribute
to the constant term when the active truncation exceeds 3N.
-/
noncomputable section
namespace Turns.Reversal.Straight
open Finset Mark
open scoped Polynomial

variable {K : Type*} [NormedField K]

theorem Mark.Projection.freeze_match (n t : ℕ) (hn : 0<n) (ht : 3*n<t)
    (d : Deg) (hd : d.1 5=0) :
    ((clear (row K n t)).coeff d).eval 1 = ((Frozen.fullRow K n).coeff d).eval 1 := by
  rw [row_zero_clear _ _ hn hd,Frozen.fullRow,AddMonoidAlgebra.coeff_sum,Finset.sum_apply',
    ←Polynomial.coe_evalRingHom,map_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [raw_zero k t hn hd]
  exact (congrArg (evalOne K) (contract_active (K:=K) n k t ht d)).trans
    (contract_frozen (K:=K) n k (Finset.mem_range.mp hk) d)

namespace Infinity

variable {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ} {a : Input x P c y}

theorem Cutoff.fixed (u : Cutoff a) (hn : 0 < u.N) (ht : 3*u.N < u.T)
    (s : Deg) (h0 : s.1 5 = 0) (hw : weight s.1 ≤ 12) :
    (((u.logs s.1).F).coeff s).eval 1 =
      ((Mark.Frozen.fullRow K u.N).coeff s).eval 1 := by
  rw [u.coeff _ (test_mem rfl h0 hw)]
  exact Mark.Projection.freeze_match _ _ hn ht _ h0

end Infinity
end Turns.Reversal.Straight
