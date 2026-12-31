import Turns.ReversalProjectionFluxOldBase
import Turns.ReversalProjectionFluxOldScale
import Turns.ReversalProjectionFluxOldBounds

/-! # Orders of the transformed parameters and phases -/
noncomputable section
namespace Turns.Reversal.Straight.Flux.Old
open PowerSeries Infinity.Jet

variable (K : Type*) [Field K]

private theorem xBound : At 2 (C (x K).val) :=
  At.tick 2 (1 : Phase K)

private theorem xiBound : At (-2) (C ((x K)⁻¹).val) :=
  At.tick (-2) (1 : Phase K)

private theorem paramBound (j : Fin 5) : At 2 (C (param K j)) :=
  At.tick 2 (ProjectionMoments.const (MvPolynomial.X j))

private theorem scalBound (c : K) : At 0 (C (scal K c)) :=
  At.tick 0 (ProjectionMoments.const (MvPolynomial.C c))

private theorem tBound : At 2 (X * C ((x K)⁻¹).val) :=
  At.X.mul_le (xiBound K) (by decide)

private theorem aBound : At 2 (X^2 * C ((x K)⁻¹).val) :=
  (At.X.pow 2).mul_le (xiBound K) (by decide)

theorem stateBound : StateBound (s K) := by
  have hE := At.X.mul (paramBound K 1)
  have hA := (paramBound K 0).sub (eight.mul_le hE (by decide))
  have hF := ((paramBound K 2).sub (two.mul_le (paramBound K 3) (by decide))).add
    (four.mul_le hE (by decide))
  exact ⟨At.X.mono (by decide),aBound K,
    (At.X.mul hA).mul_le (scalBound K (1/2)) (by decide), hE.mono (by decide),
    paramBound K 4,paramBound K 3,
    (At.X.mul_le hF (show (2 : ℤ) ≤ 4+2 by decide)).sub (two.mul_le (paramBound K 4) (by decide)),
    tBound K,xBound K,hA.mul_le (xBound K) (by decide),
    (paramBound K 1).mul_le (xBound K) (by decide),hF.mul_le (xBound K) (by decide)⟩

variable (m N : ℕ) (j : Fin 3)

private theorem wBound : At 1 (C (W K j)) :=
  At.tick 1 (ProjectionMoments.V j + ProjectionMoments.W j)

private theorem vBound : At 1 (C (U K j)) :=
  At.tick 1 (ProjectionMoments.V j)

private theorem viBound : At (-1) (C (Ui K j)) :=
  At.tick (-1) (ProjectionMoments.W j)

theorem ratioBound : At 1 (Transform.scale (x K) * C (U K j)) :=
  (scale K).mul_le (vBound K j) (by decide)

theorem siteBound : SiteBound (i K m N j) := by
  unfold i Transform.phase
  dsimp only
  split
  · have hw := (At.one.add ((aBound K).mono (by decide))).sub ((vBound K j).mono (by decide))
    have hg := geometric ((ratioBound K j).mono (by decide)) N
    exact ⟨hw,At.zero _,viBound K j,(scale K).mul_le hg (by decide)⟩
  · have hw := (wBound K j).mul (tBound K)
    have hg := geometric ((hw.mono (by decide)).sub ((aBound K).mono (by decide))) N
    exact ⟨hw.mono (by decide),wBound K j,hg.mono (by decide),At.zero _⟩

end Turns.Reversal.Straight.Flux.Old
