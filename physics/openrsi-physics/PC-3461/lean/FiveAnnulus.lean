import FiveWide
import Mathlib.Analysis.Complex.Schwarz

/- FIVE_GLOBAL.md. The holomorphic chart and the Taylor polynomial
through degree 31 are inputs. The remainder estimate and annular
exclusion do not require a computer interval checker. -/
open MeasureTheory Metric Set Asymptotics
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Five

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Γ P : E → ℂ} {x : E} {s Z ρ : ℝ}

def outer : ℝ := 45/1000

/-- The polynomial P is specified by analyticity, its Taylor agreement
with Γ, and two bounds. Its real upper bound is used only at the candidate. -/
structure Chart (Γ P : E → ℂ) : Prop where
  chart : DifferentiableOn ℂ Γ (ball 0 outer)
  polynomial : DifferentiableOn ℂ P (ball 0 outer)
  same : Γ 0 = P 0
  taylor : (fun x => Γ x - P x) =o[𝓝 0] (fun x => ‖x‖^31)
  chart_bound : ∀ x ∈ ball 0 outer, ‖Γ x‖ ≤ 120*outer^2
  polynomial_bound : ∀ x ∈ ball 0 outer, ‖P x‖ ≤ 57/1000

theorem schwarz (h : Chart Γ P) (hx : ‖x‖ ≤ 37/1000) :
    ‖Γ x - P x‖ ≤ 3/10 * (‖x‖/outer)^32 := by
  let f := fun z => Γ z - P z
  have hd : DifferentiableOn ℂ f (ball 0 outer) := h.chart.sub h.polynomial
  have hf : f 0 = 0 := by simp [f,h.same]
  have hm : MapsTo f (ball 0 outer) (closedBall (f 0) (3/10)) := by
    intro z hz
    rw [mem_closedBall, hf, dist_zero_right]
    refine (norm_sub_le (Γ z) (P z)).trans ?_
    have hg := h.chart_bound z hz
    unfold outer at hg
    linarith only [hg,h.polynomial_bound z hz]
  have ht : (fun z => f z - f 0) =o[𝓝 0] (fun z => ‖z - 0‖^31) := by
    simp only [hf,sub_zero]
    exact h.taylor
  have hb : x ∈ ball 0 outer := by
    rw [mem_ball,dist_zero_right]
    exact hx.trans_lt (by norm_num [outer])
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm ht hb
  rw [hf,dist_zero_right,dist_zero_right] at he
  exact he

private theorem tail_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (a/outer)^32 ≤ (b/outer)^32 :=
  pow_le_pow_left₀ (div_nonneg ha (by norm_num [outer]))
    (div_le_div_of_nonneg_right hab (by norm_num [outer])) 32

/-- Two rational subintervals suffice to separate the upper bound
from the lower angular cutoff. -/
theorem annulus (hl : 12/1000 ≤ ρ) (hu : ρ ≤ 37/1000) :
    (158/1000)^2/(4*(118/10)) - (44/10)*ρ^2 + 6/100000 +
      3/10 * (ρ/outer)^32 < -(1/100000) := by
  have hp : 0 ≤ ρ := by linarith
  rcases le_total ρ (25/1000) with hm|hm
  · have e := tail_mono hp hm
    have hs := (sq_le_sq₀ (by norm_num) hp).mpr hl
    norm_num [outer] at e ⊢
    linarith only [hs,e]
  · have e := tail_mono hp hu
    have hs := (sq_le_sq₀ (by norm_num) hp).mpr hm
    norm_num [outer] at e ⊢
    linarith only [hs,e]

theorem inner (h : Chart Γ P) (hx : ‖x‖ = √(s^2+Z^2))
    (hu : ‖x‖ ≤ 37/1000) (hl : -(1/100000) ≤ (Γ x).re)
    (hp : (P x).re ≤ (158/1000)*|Z| - (162/10)*Z^2 - (44/10)*s^2 + 6/100000) :
    ‖x‖ < 12/1000 := by
  by_contra! hm
  have he := (Complex.re_le_norm (Γ x-P x)).trans (schwarz h hu)
  rw [Complex.sub_re] at he
  have hs : ‖x‖^2 = s^2+Z^2 := by rw [hx,Real.sq_sqrt (by positivity)]
  have hg : (158/1000)*|Z| - (118/10)*Z^2 ≤ (158/1000)^2/(4*(118/10)) := by
    rw [← sq_abs Z]
    linarith only [sq_nonneg (2*(118/10)*|Z| - 158/1000)]
  linarith only [annulus hm hu,he,hs,hg,hl,hp]

def resonance : ℝ :=
  let m := (1-scale)/3
  8*m^3*(1-m)^2*(1-2*m)

theorem logLevel {K : ℝ}
    (hk : resonance * Real.exp (-(1/100000)*scale^2) ≤ K) :
    -(1/100000) ≤ Real.log (K/resonance)/scale^2 := by
  have hp : 0 < resonance := by norm_num [resonance,scale]
  have he := (le_div_iff₀ hp).mpr
    (show Real.exp (-(1/100000)*scale^2)*resonance ≤ K by rwa [mul_comm])
  have h := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at h
  exact (le_div_iff₀ (by norm_num [scale] : 0 < scale^2)).mpr h

/-- A candidate on the real slice of the enlarged analytic chart. -/
def RealSlice (Γ P : E → ℂ) (K s Z : ℝ) : Prop :=
  ∃ x, ‖x‖ = √(s^2+Z^2) ∧ (Γ x).re = Real.log (K/resonance)/scale^2 ∧
    (P x).re ≤ (158/1000)*|Z| - (162/10)*Z^2 - (44/10)*s^2 + 6/100000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p n f v j : Ω → ℝ}
    {σ Y W V K : ℝ}

/-- Join the full-width Jacobi argument to the analytic-chart exclusion.
A real slice is needed only after establishing the enlarged radius. -/
theorem chartCapture (h : Profile μ p n f v j σ s Y W V)
    (small : σ < 1/100 → (1-kernel (1/100)*(1/100))*(s^2+Z^2) ≤
      coeff*(1+kernel (1/100)*(1/100))*σ^2)
    (large : 1/100 ≤ σ → ∃ D W₀ T₀ R, Comparison σ D W₀ T₀ R (1/100000) ∧
      Cauchy σ R ∧ √17 * (R-coeff*scale*σ^2) ≤ Y ∧ Flux μ p n σ V Z Y)
    (hk : resonance * Real.exp (-(1/100000)*scale^2) ≤ K)
    (hc : Chart Γ P)
    (slice : σ < 39/1000 → √(s^2+Z^2) < 37/1000 → RealSlice Γ P K s Z) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 12/1000 := by
  obtain ⟨hσ,hu⟩ := fullRadius h small large
  obtain ⟨x,hx,hg,hp⟩ := slice hσ hu
  have hi := inner hc hx (hx.le.trans hu.le) ((logLevel hk).trans hg.ge) hp
  exact ⟨hσ,hx.ge.trans_lt hi⟩

#print axioms schwarz
#print axioms annulus
#print axioms inner
#print axioms logLevel
#print axioms chartCapture
end PC3461.Projection.Five
end
