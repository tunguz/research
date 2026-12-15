import EvansGeometryChart
import EvansEndFamily
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Check the coordinate formulas against the equal-spin coframe and
attach the inner gauge obstruction to the matched radial data. -/
open Set Filter Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PC3461.Evans.Geometry

/-- t=y/x with x=y+s, s=7/5. Here D=x²+s²(1+2s). -/
theorem kerr_chart {y : ℝ} (hy : 0 < y) :
    let x := y+7/5
    let t := y/x
    let D := x^2 + (7/5)^2*(19/5)
    let a := x+19/5
    t ∈ Ioo (0:ℝ) 1 ∧
    lapse t ^ 2 = x/(4*a) ∧ fibre t = D/x^2 ∧
    timeCoeff t = x*a/((19/14)*D) ∧ cross t/fibre t = (x^2-(7/5)^2)/D ∧
    x * (t * (1-t)) = 7/5*t := by
  let x := y+7/5
  let t := y/x
  let D := x^2 + (7/5)^2*(19/5)
  let a := x+19/5
  have hx : 0 < x := by unfold x; positivity
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 < a := by unfold a; positivity
  have h : 1-t = (7/5)/x := by
    unfold t
    field_simp
    unfold x
    ring
  have hL : lapseRatio t = a/x := by
    rw [lapseRatio, h]
    unfold a
    field_simp
  have hb : fibre t = D/x^2 := by
    rw [fibre, h]
    unfold D
    field_simp
  refine ⟨⟨div_pos hy hx, (div_lt_iff₀ hx).mpr (by unfold x; linarith)⟩, ?_, hb, ?_, ?_, ?_⟩
  · change lapse t ^ 2 = x/(4*a)
    rw [lapse, hL, div_pow, mul_pow, Real.sq_sqrt (div_pos ha hx).le]
    field_simp
    ring
  · change timeCoeff t = x*a/((19/14)*D)
    rw [timeCoeff, hL, hb]
    field_simp
  · change cross t/fibre t = (x^2-(7/5)^2)/D
    rw [cross, h, hb]
    field_simp
  · change x * (t * (1-t)) = 7/5*t
    rw [h]
    field_simp

theorem compact_rate (u : ℝ) :
    let t := Real.exp u / (Real.exp u + 7/5)
    HasDerivAt (fun v => Real.exp v / (Real.exp v + 7/5)) (t*(1-t)) u := by
  have h := Real.hasDerivAt_exp u
  apply (h.div (h.add_const (7/5)) (by positivity)).congr_deriv
  field_simp

def coframe (t μ : ℝ) : Matrix Tangent Tangent ℝ :=
  !![t, 0, 0, 0;
     cross t/fibre t, 1, 0, μ/2;
     0, 0, 1, 0;
     0, 0, 0, 1]

def diagonalMetric (t μ : ℝ) : Matrix Tangent Tangent ℝ :=
  Matrix.diagonal ![-timeCoeff t, fibre t, 1/(4*(1-μ^2)), (1-μ^2)/4]

theorem metric_from_coframe (t μ : ℝ) :
    (coframe t μ)ᵀ * diagonalMetric t μ * coframe t μ = metric t μ := by
  have hb : 0 < fibre t := by unfold fibre; positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, coframe, diagonalMetric, Matrix.diagonal_apply,
      metric, Fin.sum_univ_succ] <;> field_simp
  ring

/-- Full j=2 harmonic tensor in the moving coframe. -/
def amplitudes (μ : ℝ) (q : Values) : Matrix Tangent Tangent ℝ :=
  let v := 1-μ^2
  let Y := (3*μ^2-1)/2
  let G := 3*μ
  let J := (3:ℝ)/2
  !![Y*q 0, Y*q 1, G*q 2, G*v*q 3;
     Y*q 1, Y*q 4, G*q 5, G*v*q 6;
     G*q 2, G*q 5, Y*q 7/v + J*q 8, J*v*q 9;
     G*v*q 3, G*v*q 6, J*v*q 9, v*Y*q 7-J*v^2*q 8]

theorem harmonic_from_coframe (t μ : ℝ) (q : Values) {i j : Tangent} (hi : i ≠ 0)
    (hj : j ≠ 0) :
    ((coframe t μ)ᵀ * amplitudes μ q * coframe t μ) i j = harmonic μ q i j := by
  fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num at hj <;>
    norm_num [Matrix.mul_apply, coframe, amplitudes, harmonic, Fin.sum_univ_succ] <;> ring

/-- The actual output of the conditional matching theorem includes nonzero
coefficients on both sides. Its inner response cannot be the restriction of
a pure gauge on any smaller collar, even with an unseparated generator. -/
theorem matched_non_gauge (a : Route .inner) (b : Route .outer)
    (hc : Checked a.leg b.leg)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (a.leg.output σ) (b.leg.output σ)) :
    ∃ σ : ℝ, ∃ hσ : σ ∈ Ioo lo hi, 0 < σ ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧
      ∃ u v g : Amplitude, u ≠ 0 ∧ v ≠ 0 ∧
        a.leg.output σ *ᵥ u + b.leg.output σ *ᵥ v + Junction.gauge (w σ) *ᵥ g = 0 ∧
        (∀ r, a.leg.output σ *ᵥ u ≠ Junction.gauge (w σ) *ᵥ r) ∧
        (∀ r, b.leg.output σ *ᵥ v ≠ Junction.gauge (w σ) *ᵥ r) ∧
        ¬ Pure (w σ) (fun t => (he σ hσ).transport.eval t (a.leg.output σ *ᵥ u)) := by
  obtain ⟨σ,hσ,hs,⟨u,v,g,hu,hv,hjet,hx,hy⟩,hl,hr,_⟩ := matched_of_trials a b hc he
  exact ⟨σ,hσ,hs,hl,hr,u,v,g,hu,hv,hjet,hx,hy,
    no_chart_gauge hs hu ((he σ hσ).inLimit u)⟩

#print axioms kerr_chart
#print axioms compact_rate
#print axioms metric_from_coframe
#print axioms harmonic_from_coframe
#print axioms matched_non_gauge
end PC3461.Evans.Geometry
