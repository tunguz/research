import EvansGeometryMode

/-! Passing from ordinary continuously differentiable chart components to
the continuous-function derivative used for Haar projection. No uniform
assumption is needed on the behavior of the vector near the horizon. -/
open Set Filter Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PC3461.Evans.Geometry

/-- Ordinary coordinate derivatives, continuous jointly in the differentiated
coordinate and the two phase angles. This is local in the coordinate. -/
def Partial (f : ℝ → Profile) (q : Profile) (x : ℝ) : Prop :=
  ∃ D : ℝ → Angles → ℝ, (∀ a, D x a = q a) ∧
    (∀ᶠ u in 𝓝 x, ∀ a, HasDerivAt (fun z => f z a) (D u a) u) ∧
    ∀ a, ContinuousAt (fun p : ℝ × Angles => D p.1 p.2) (x,a)

theorem Partial.uniform {f : ℝ → Profile} {q : Profile} {x : ℝ}
    (h : Partial f q x) : HasDerivAt f q x := by
  obtain ⟨D,hq,hd,hc⟩ := h
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε he
  have hub : ∀ᶠ t in 𝓝 x, ∀ a ∈ (univ : Set Angles), ‖D t a - q a‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro a _
    have hh := ((hc a).sub ((q.continuous.comp continuous_snd).continuousAt)).norm
    exact hh.tendsto.eventually_lt_const (by simpa [hq] using he)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (hd.and hub)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro a
  let g : ℝ → ℝ := fun t => f t a - (t-x)*q a
  have hg (t : ℝ) (ht : t ∈ Metric.ball x δ) : HasDerivAt g (D t a - q a) t := by
    have h₁ := (hb ht).1 a
    have h₂ := ((hasDerivAt_id' t).sub_const x).mul_const (q a)
    exact (h₁.sub h₂).congr_deriv (by simp)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hg t ht).differentiableAt)
    (fun t ht => by rw [(hg t ht).deriv]; exact ((hb ht).2 a (mem_univ a)).le)
    (convex_ball x δ) (Metric.mem_ball_self hδ) hy
  simpa [g, smul_eq_mul, sub_right_comm] using hm

/-- Scalar version of Field. Only ordinary partial derivatives and their
joint continuity enter. -/
structure Components where
  val : ℝ → ℝ → ℝ → Profile
  D : Tangent → ℝ → ℝ → ℝ → Profile
  time : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Partial (fun u => val t u μ) (D 0 t τ μ) τ
  psi : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Partial (fun h => translate (val t τ μ) (hopf h)) (D 1 t τ μ) 0
  lat : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Partial (fun u => val t τ u) (D 2 t τ μ) μ
  phi : ∀ t τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Partial (fun h => translate (val t τ μ) (azimuth h)) (D 3 t τ μ) 0

def Components.field (f : Components) : Field where
  val := f.val
  D := f.D
  time := fun t τ μ hm => (f.time t τ μ hm).uniform
  psi := fun t τ μ hm => (f.psi t τ μ hm).uniform
  lat := fun t τ μ hm => (f.lat t τ μ hm).uniform
  phi := fun t τ μ hm => (f.phi t τ μ hm).uniform

/-- An ordinary coordinate vector on the untouched inner collar whose Lie
derivative has zero radial entries. The equations here are scalar at each
point. The factor x ṫ = (7/5)t is proved in kerr_chart. -/
structure Vector (d : ℝ) where
  U : Components
  V : Tangent → Components
  dU : ℝ → ℝ → ℝ → Profile
  dV : Tangent → ℝ → ℝ → ℝ → Profile
  hu : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Partial (fun z => U.val z τ μ) (dU t τ μ) t
  hv : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i,
    Partial (fun z => (V i).val z τ μ) (dV i t τ μ) t
  uu : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ a : Angles,
    t*(1-t)*(deriv (fun z => lapse z ^ 2) t * U.val t τ μ a +
      (2*lapse t^2)*dU t τ μ a) = 0
  ui : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i, ∀ a : Angles,
    lapse t^2 * U.D i t τ μ a + (7/5*t)*(∑ j, metric t μ i j * dV j t τ μ a) = 0

variable {d : ℝ}

def Vector.chart (F : Vector d) : Chart d where
  U := F.U.field
  V := fun i => (F.V i).field
  diffU := fun t ht τ μ hm => (F.hu t ht τ μ hm).uniform.differentiableAt
  diffV := fun t ht τ μ hm i => (F.hv t ht τ μ hm i).uniform.differentiableAt
  uu := by
    intro t ht τ μ hm
    apply ContinuousMap.ext
    intro a
    simp only [lieUU, Components.field, (F.hu t ht τ μ hm).uniform.deriv,
      ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.zero_apply, smul_eq_mul]
    exact F.uu t ht τ μ hm a
  ui := by
    intro t ht τ μ hm i
    apply ContinuousMap.ext
    intro a
    have h (j : Tangent) :
        deriv (fun z => (F.V j).val z τ μ) t = F.dV j t τ μ :=
      (F.hv t ht τ μ hm j).uniform.deriv
    simp only [lieMixed, Components.field, h, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.zero_apply, smul_eq_mul, Fin.sum_univ_succ, Tangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simpa only [Fin.sum_univ_succ, Tangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using F.ui t ht τ μ hm i a

/-- Test the raw pointwise spatial entries in the moving j=2 coframe.
The unknown Q is the normalized radial response Q_physical/t. -/
def Vector.realizes (F : Vector d) (lam : ℝ) (Q : Response) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i j : Tangent, i ≠ 0 → j ≠ 0 →
    ∀ a : Angles,
    metricDot t μ i j * F.U.val t τ μ a +
    deriv (fun u => metric t u i j) μ * (F.V 2).val t τ μ a +
    (∑ l, (metric t μ l j * (F.V l).D i t τ μ a +
           metric t μ i l * (F.V l).D j t τ μ a)) =
    t * (Real.exp (lam*τ) *
      ((coframe t μ)ᵀ * amplitudes μ (Q t) * coframe t μ) i j)

theorem Vector.pure (F : Vector d) (hd : d ∈ Ioc (0:ℝ) 1) {lam : ℝ} {Q : Response}
    (h : F.realizes lam Q) : Pure lam Q := by
  refine ⟨d, hd.1, hd.2, F.chart, ?_⟩
  intro t ht τ μ hm i j hi hj
  apply ContinuousMap.ext
  intro a
  have he := h t ht τ μ hm i j hi hj a
  rw [harmonic_from_coframe _ _ _ hi hj] at he
  simpa only [Radial.lie, Chart.radial, chart, Components.field, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.const_apply, smul_eq_mul, Fin.sum_univ_succ, Tangent, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    using he

theorem no_vector {σ lam : ℝ} {a : Amplitude} {Q : Response} (hs : 0 < σ)
    (ha : a ≠ 0)
    (hl : ∀ i, Tendsto (fun t => Q t i / ingoing σ t) (𝓝[>] (0:ℝ)) (𝓝 (innerSeed a i)))
    (hd : d ∈ Ioc (0:ℝ) 1) (F : Vector d) : ¬ F.realizes lam Q :=
  fun h => no_chart_gauge hs ha hl (F.pure hd h)

/-- The matched inner response is not a Lie derivative on any inner collar.
Only ordinary scalar coordinate equations are used for the generator. -/
theorem matched_no_vector (a : Route .inner) (b : Route .outer)
    (hc : Checked a.leg b.leg)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (a.leg.output σ) (b.leg.output σ)) :
    ∃ σ : ℝ, ∃ hσ : σ ∈ Ioo lo hi, 0 < σ ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧
      ∃ u v g : Amplitude, u ≠ 0 ∧ v ≠ 0 ∧
        a.leg.output σ *ᵥ u + b.leg.output σ *ᵥ v + Junction.gauge (w σ) *ᵥ g = 0 ∧
        (∀ r, a.leg.output σ *ᵥ u ≠ Junction.gauge (w σ) *ᵥ r) ∧
        (∀ r, b.leg.output σ *ᵥ v ≠ Junction.gauge (w σ) *ᵥ r) ∧
        ∀ δ ∈ Ioc (0:ℝ) 1, ∀ F : Vector δ,
          ¬ F.realizes (w σ) (fun t => (he σ hσ).transport.eval t (a.leg.output σ *ᵥ u)) := by
  obtain ⟨σ,hσ,hs,hl,hr,u,v,g,hu,hv,hjet,hx,hy,hn⟩ := matched_non_gauge a b hc he
  exact ⟨σ,hσ,hs,hl,hr,u,v,g,hu,hv,hjet,hx,hy,fun _ hd F h => hn (F.pure hd h)⟩

#print axioms Partial.uniform
#print axioms Components.field
#print axioms Vector.chart
#print axioms Vector.pure
#print axioms no_vector
#print axioms matched_no_vector
end PC3461.Evans.Geometry
