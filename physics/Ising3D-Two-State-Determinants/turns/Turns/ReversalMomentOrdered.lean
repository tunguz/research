import Turns.ReversalMomentInstantiate
import Turns.ReversalMomentRead
import Turns.ReversalMomentRoot

/-! # Evaluation of the lower single-axis sum at arbitrary order -/

noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles PowerSeries Analytic
open Cone (representative oneActive)

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

theorem lower_realized (h₃ : ‖(3:K)‖ < 1) {x j q p e b g : K}
    (hx : ‖x‖ < 1) (hj : ‖j‖ < 1) (hq : ‖q‖ < 1) (S : Scale p e b (2*g)) :
    ∃ d : SingleRoot S, ∀ k : ℕ,
      (∑' m, S.χ^(k+1) * representative oneActive k (k+1)
        (coeff m (logOf (Cone.symbol x j q (S.P:K) S.E (S.half h₃) S.B)))) =
            lower d.η d.L k := by
  obtain ⟨μ,a,hμ,hμ',h⟩ := realize hx hj hq (p:=(S.P:K)) (e:=(S.E:K))
    (g:=(S.half h₃:K)) (b:=(S.B:K)) S.P.property S.E.property
    (S.half h₃).property S.B.property (Mono.d₂_bound K) (Mono.d₃_bound K)
  refine ⟨h.root (S:=S) hμ hμ',fun k => ?_⟩
  refine Eq.trans ?_ (sum_ordered h hμ hμ' S.χ k)
  exact tsum_congr fun m => congrArg (S.χ^(k+1) * ·) (h.entry_formula k m)

end Turns.ReversalMoment
