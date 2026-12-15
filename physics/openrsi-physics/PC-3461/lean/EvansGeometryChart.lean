import EvansGeometryGauge
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Solve the vanishing uu and ui entries of the Lie derivative in
the coordinate chart u = log y, t = y/x. The prospective vector is
arbitrary. Both derivative factors ṫ and x ṫ are kept in the equations. -/
open Set Filter Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PC3461.Evans.Geometry

def inverseMetric (t μ : ℝ) : Matrix Tangent Tangent ℝ :=
  let b := fibre t
  let c := cross t
  let a := timeCoeff t * t^2
  let v := 1-μ^2
  !![-1/a, c/(a*b), 0, 0;
      c/(a*b), 1/b-c^2/(a*b^2)+μ^2/v, 0, -2*μ/v;
      0, 0, 4*v, 0;
      0, -2*μ/v, 0, 4/v]

theorem metric_inverse {t μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hm : μ ∈ Ioo (-1:ℝ) 1) :
    inverseMetric t μ * metric t μ = 1 := by
  have hv : 1-μ^2 ≠ 0 := by
    have h := mul_pos (show 0 < 1+μ by linarith [hm.1]) (show 0 < 1-μ by linarith [hm.2])
    linarith
  have hb : 0 < fibre t := by unfold fibre; positivity
  have ha : 0 < timeCoeff t := by
    have hp := sub_pos.mpr ht.2
    unfold timeCoeff lapseRatio
    positivity
  have ht' := ht.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, inverseMetric, metric, Matrix.one_apply, Fin.sum_univ_succ]
    <;> field_simp <;> ring

private theorem invert {A B : Matrix Tangent Tangent ℝ} (h : B*A = 1)
    (Y : Tangent → Profile) (i : Tangent) :
    ∑ k, B i k • (∑ j, A k j • Y j) = Y i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp [ite_smul]

/-- The uu and ui coordinate components of ℒ_X g, in the order
X = U ∂u + Vᵢ ∂ᵢ. No radial gauge displacement equations are assumed. -/
def lieUU (U : Field) (t τ μ : ℝ) : Profile :=
  (t*(1-t)) • (deriv (fun z => lapse z ^ 2) t • U.val t τ μ +
     (2*lapse t^2) • deriv (fun z => U.val z τ μ) t)

def lieMixed (U : Field) (V : Tangent → Field) (t τ μ : ℝ) (i : Tangent) : Profile :=
  (lapse t^2) • U.D i t τ μ +
  (7/5*t) • (∑ j, metric t μ i j • deriv (fun z => (V j).val z τ μ) t)

theorem normal_equation {t τ μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    {U : Field} (hu : DifferentiableAt ℝ (fun z => U.val z τ μ) t)
    (hn : lieUU U t τ μ = 0) :
    HasDerivAt (fun z => lapse z • U.val z τ μ) 0 t := by
  have hp := lapse_pos ht.2
  have h₁ := sub_pos.mpr ht.2
  have h₂ := ht.1
  have hL : DifferentiableAt ℝ lapse t := by
    unfold lapse lapseRatio
    fun_prop (disch := positivity)
  have hpow : deriv (fun z => lapse z ^ 2) t = 2*lapse t*deriv lapse t := by
    change deriv (lapse ^ 2) t = _
    simpa using (hL.hasDerivAt.pow 2).deriv
  unfold lieUU at hn
  rw [hpow] at hn
  apply (hL.hasDerivAt.fun_smul hu.hasDerivAt).congr_deriv
  apply smul_right_injective Profile (show t*(1-t)*(2*lapse t) ≠ 0 by positivity)
  dsimp only
  rw [smul_zero, ← hn]
  module

theorem mixed_equation {t τ μ : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : μ ∈ Ioo (-1:ℝ) 1) (U : Field) (V : Tangent → Field)
    (hv : ∀ j, DifferentiableAt ℝ (fun z => (V j).val z τ μ) t)
    (he : ∀ i, lieMixed U V t τ μ i = 0) (i : Tangent) :
    HasDerivAt (fun z => (V i).val z τ μ)
      (∑ j, (-(lapse t^2)/(7/5*t)*inverseMetric t μ i j) • U.D j t τ μ) t := by
  let Y : Tangent → Profile := fun j => deriv (fun z => (V j).val z τ μ) t
  have hY (k : Tangent) : ∑ j, metric t μ k j • Y j =
      (-(lapse t^2)/(7/5*t)) • U.D k t τ μ := by
    have ht' := ht.1
    have hp : (7:ℝ)/5*t ≠ 0 := by positivity
    apply smul_right_injective Profile hp
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hp, neg_smul]
    exact eq_neg_of_add_eq_zero_right (he k)
  apply (hv i).hasDerivAt.congr_deriv
  change Y i = _
  calc
    _ = ∑ k, inverseMetric t μ i k • (∑ j, metric t μ k j • Y j) :=
      (invert (metric_inverse ht hm) Y i).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hY, smul_smul, mul_comm (inverseMetric t μ i k)]

variable {d : ℝ}

/-- Data of a coordinate vector whose Lie derivative has zero radial entries
throughout the open collar. -/
structure Chart (d : ℝ) where
  U : Field
  V : Tangent → Field
  diffU : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    DifferentiableAt ℝ (fun z => U.val z τ μ) t
  diffV : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i,
    DifferentiableAt ℝ (fun z => (V i).val z τ μ) t
  uu : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, lieUU U t τ μ = 0
  ui : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i, lieMixed U V t τ μ i = 0

def Chart.radial (g : Chart d) (hd : d ≤ 1) : Radial d where
  U := g.U
  V := g.V
  B := fun t μ i j => -(lapse t^2)/(7/5*t)*inverseMetric t μ i j
  normal := fun t ht τ μ hm => normal_equation ⟨ht.1, ht.2.trans_le hd⟩
    (g.diffU t ht τ μ hm) (g.uu t ht τ μ hm)
  mixed := fun t ht τ μ hm => mixed_equation ⟨ht.1, ht.2.trans_le hd⟩ hm g.U g.V
    (g.diffV t ht τ μ hm) (g.ui t ht τ μ hm)

def Pure (lam : ℝ) (Q : Response) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ hd : d ≤ 1, ∃ g : Chart d,
    ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i j : Tangent, i ≠ 0 → j ≠ 0 →
    (g.radial hd).lie t τ μ i j =
      ContinuousMap.const Angles (t * (Real.exp (lam*τ) * harmonic μ (Q t) i j))

theorem Pure.spatial {lam : ℝ} {Q : Response} (h : Pure lam Q) : SpatialGauge lam Q := by
  obtain ⟨d,hp,hd,g,he⟩ := h
  exact ⟨d,hp,hd,g.radial hd,he⟩

theorem no_chart_gauge {σ lam : ℝ} {a : Amplitude} {Q : Response} (hs : 0 < σ)
    (ha : a ≠ 0)
    (hl : ∀ i, Tendsto (fun t => Q t i / ingoing σ t) (𝓝[>] (0:ℝ)) (𝓝 (innerSeed a i))) :
    ¬ Pure lam Q := fun h => no_spatial_gauge hs ha hl h.spatial

#print axioms metric_inverse
#print axioms normal_equation
#print axioms mixed_equation
#print axioms Chart.radial
#print axioms no_chart_gauge
end PC3461.Evans.Geometry
