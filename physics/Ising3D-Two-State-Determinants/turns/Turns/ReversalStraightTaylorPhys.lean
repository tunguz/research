import Turns.ReversalStraightTaylorLink
import Turns.ReversalStraightTaylorFinite
import Turns.ReversalStraightTaylorRawSupport
import Turns.ReversalStraightTaylorEmbedLog
import Turns.ReversalStraightTaylorLast
import Turns.ReversalStraightGrowthPhys
import Turns.ReversalStraightTaylorChange

/-!
# Thermal Taylor rows of the integral Laurent expansion

Use a finite raw logarithm, then combine all signed sectors up to order
`mass d`. The moment transform on inactive axes only needs an inverse
cutoff above twice the radial degree. The logarithm needs thermal orders
up to `n + mass d`. Both conditions hold eventually for each fixed
parameter index and thermal degree.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset PowerSeries Filter
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]

theorem raw_physical (m : ℕ) (d : Exp) (n N : ℕ)
    (hN : 2*d 5 < N) (hL : n + Straight.Taylor.mass d ≤ N) :
    frontCoeff m d n (partialLog N (raw K m N)) =
      panel m d n (straightLog K) := by
  change frontCoeff m d n (rawLog K m N) = _
  rw [← inactiveSub_rawLog]
  refine (front_panel_sum m d n N (rawLog K 3 N) ?_).trans ?_
  · intro u hu
    obtain ⟨h₁,h₂⟩ := rawLog_support K N hu
    rw [frontCoeff_inactiveSub_monomial m d n N u _ h₁ hN, panel_monomial m d n _ _ h₂]
  · exact panel_ext m d n (fun y hy => embedJet_rawLog K (hy.trans hL))

theorem phys (K : Type*) [NormedField K] [CharZero K] : Phys (Straight.Taylor.F K) := by
  intro d n
  filter_upwards [eventually_gt_atTop (2*d 5),
    eventually_ge_atTop (n + Straight.Taylor.mass d)] with N hN hL
  simp_rw [raw_physical (K:=K) _ d n N hN hL]
  rw [panel_full]
  exact Straight.Taylor.last K n d

end Turns.Reversal.Straight.Infinity.Jet
