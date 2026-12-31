import Turns.ReversalMixedAuxSolutionIntegral
import Turns.ReversalMixedAuxSolutionRowFinal
import Turns.ReversalMixedAuxSolutionCurve

/-!
# Vanishing of all projected Euler rows on the auxiliary axis

The logarithm before Euler differentiation at each fixed perturbation
order is a genuine polynomial in the bond variable. Consequently every
pole group projection of the full Euler derivative at that order is zero.
-/
noncomputable section
namespace Turns.ReversalMixed.Implicit
open PowerSeries Reversal.Poles Projection.Mixed
open Turns.ReversalMixed.Axis.Poly

variable {K : Type*} [Field K] [CharZero K]

theorem axis_row_log (B Q e b : K) (P : K⟦X⟧) (G : Axis.Poly.A K)
    (h : equation' (X*C e) (C B) (X*C b) P (C Q) (emit K G)) (N : ℕ) :
    axisRow B Q e b P N = slice N (-logOf (1-C (X*C e)*emit K G)) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_axisRow,Axis.axis_specialized,slice_coeff]
  exact congrArg (coeff N) (Axis.curved_axis_log _ _ _ _ _ _ h (zero_at_Y h) n)

theorem axis_row_poly (B Q e b : K) (P : K⟦X⟧) (G : Axis.Poly.A K)
    (h : equation' (X*C e) (C B) (X*C b) P (C Q) (emit K G)) (N : ℕ) :
    ∃ q : Polynomial K, axisRow B Q e b P N = q := by
  rw [axis_row_log _ _ _ _ _ _ h]
  exact log_poly _ _ (by simp) (zero_at_Y h) _

section
variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CharZero L]

theorem axis_formal (x z e b : integers L) :
    ∃ Y : (integers L)⟦X⟧, constantCoeff Y = 0 ∧
      ∀ n, axisDiag x z e b Y n ∈ (Match.g₁ L).split.right := by
  let φ := (integers L).subtype
  obtain ⟨P,G,hP,hG⟩ := solution_curve φ (X*C e) (C (1+z)) (X*C b) (C (1+x))
    (by simp) (by simp)
  simp only [map_mul,map_X,map_C] at hG
  refine ⟨P-2,by rw [map_sub,hP,map_ofNat,sub_self],?_⟩
  intro n
  obtain ⟨q,hq⟩ := axis_row_poly _ _ _ _ _ _ hG n
  apply polynomial_right (q := q)
  rw [axisDiag_map,show 2 + (P - 2) = P by ring,hq]

end
end Turns.ReversalMixed.Implicit
