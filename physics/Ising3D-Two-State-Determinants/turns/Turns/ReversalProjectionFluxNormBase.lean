import Turns.ReversalPolesFluxOrder
import Turns.ReversalPolesBridge
import Turns.ReversalStraightMarkRows

/-!
# Successive finite inverses for the marked normalization

The first geometric series inverts the constant phase denominator.
The second absorbs the radial correction. Their errors have orders
at least t and N respectively in the weighted Laurent filtration.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Finset PowerSeries

section Geometric
variable {A : Type*} [CommRing A] {v b u r : Graded A}

private theorem geom_at (n : ℕ) (hu : At 1 v) :
    At 0 (∑ k ∈ range n, v^k) :=
  At.sum fun k _ => (hu.mono (by decide : (0 : ℤ) ≤ 1)).pow_zero k

private theorem geom_defect (n : ℕ) (v : Graded A) :
    (1-v)*(∑ k ∈ range n, v^k) = 1-v^n := by
  rw [← neg_sub,neg_mul,mul_geom_sum,neg_sub]

theorem mark_geom_close {N t : ℕ} (hNt : N ≤ t) (hv : At 1 v) (hb : At 1 b)
    (hu : u = ∑ k ∈ range t, v^k)
    (hr : r = ∑ k ∈ range N, (b*u)^k) :
    Close N ((1-v-b)*(u*r)) 1 := by
  have hu₀ : At 0 u := hu ▸ geom_at t hv
  have hb₁ : At 1 (b*u) := hb.mul_le hu₀ (by decide)
  have hr₀ : At 0 r := hr ▸ geom_at N hb₁
  have hu' : (1-v)*u = 1-v^t := hu ▸ geom_defect t v
  have hr' : (1-b*u)*r = 1-(b*u)^N := hr ▸ geom_defect N (b*u)
  rw [Close,← mul_assoc,sub_mul,hu',show 1-v^t-b*u = 1-b*u-v^t by ring,
    sub_mul,hr',show 1-(b*u)^N-v^t*r-1 = -((b*u)^N+v^t*r) by ring]
  exact (((hb₁.pow N).mono (by omega : (N:ℤ) ≤ 1*N)).add
    ((hv.pow t).mul_le hr₀ (by omega))).neg

end Geometric

variable (K : Type*) [Field K]

theorem mark_phase_at (j : Fin 3) : At 1 (C (U K j)) :=
  At.tick 1 _

theorem mark_radial_at : At 1 (X*C ((x K)⁻¹).val + X - X^2*C ((x K)⁻¹).val) := by
  have h : At (-2) (C ((x K)⁻¹).val) := At.tick (-2) _
  exact ((At.X.mul_le h (by decide : (1:ℤ) ≤ 4 + -2)).add
    (At.X.mono (by decide))).sub ((At.X.pow 2).mul_le h (by decide))

theorem mark_axis_close (j : Fin 3) :
    Close 1 (C (1+(x K).val-W K j)) 1 := by
  rw [Close,map_sub,map_add,map_one,add_sub_assoc,add_sub_cancel_left]
  exact ((At.tick 2 (1 : Phase K)).mono (by decide : (1 : ℤ) ≤ 2)).sub (At.tick 1 _)

section Evaluation
variable (m N t : ℕ) (j : Fin 3)
    (φ : Mark.Rep (Mark.Projection.Coeff K) →+* Graded (Phase K))

theorem mark_u_sum (hV : φ (Mark.C (ProjectionMoments.V j)) = C (U K j)) :
    φ (Mark.C ((Mark.Projection.datum K m t).u j)) =
      ∑ k ∈ range t, (C (U K j))^k := by
  let ψ : Mark.Projection.Coeff K →+* Graded (Phase K) :=
    φ.comp AddMonoidAlgebra.singleZeroRingHom
  change ψ (∑ k ∈ range t, (ProjectionMoments.V j)^k) = _
  change ψ (ProjectionMoments.V j) = _ at hV
  simp only [map_sum,map_pow,hV]

theorem mark_act_sum
    (hT : φ (Mark.C (Mark.Projection.datum K m t).t) = C ((x K)⁻¹).val)
    (hρ : φ (Mark.param 5) = X)
    (hj : j.val < m) :
    φ ((Mark.Projection.datum K m t).normal N j) =
      ∑ k ∈ range N, ((X*C ((x K)⁻¹).val + X - X^2*C ((x K)⁻¹).val) *
        φ (Mark.C ((Mark.Projection.datum K m t).u j)))^k := by
  have ha : (Mark.Projection.datum K m t).active j = true := decide_eq_true hj
  rw [Mark.Data.normal,ite_eq_left ha]
  simp only [Mark.geo,Mark.Data.actStep,Mark.Data.state,map_sum,map_pow,map_mul,map_sub,
    map_add,hT,hρ]

end Evaluation
end Turns.Reversal.Straight.Flux
