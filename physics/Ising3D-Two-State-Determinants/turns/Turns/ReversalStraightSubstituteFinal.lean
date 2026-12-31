import Turns.ReversalStraightSubstituteFixed
import Turns.ReversalStraightResonanceEnd

/-!
# From stable projected coefficients to the four second-scale faces

No single cutoff is asserted to work at every order. For the four
tests only, one pair of cutoffs is selected over a finite box. The
remaining monomials use their own cutoffs in the same logarithm rows.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity

variable {K : Type*} [NormedField K] [CharZero K]
    {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ} {a : Input x P c y}

theorem Stable.faces (h : Stable a) : ∃ l : LogRows a, ∀ v : Point K, RawFaces v l := by
  obtain ⟨u,hn,ht⟩ := h.choose (fun N => 3*N)
  refine ⟨u.logs,fun v => Mark.Frozen.rawFaces v _ (N:=u.N) (by omega)
    (fun d m hm => u.bare d m hm) ?_⟩
  intro d hw h0 s hs
  subst d
  exact u.fixed (by omega) ht s h0 hw

end Turns.Reversal.Straight.Infinity
