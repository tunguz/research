import EvansGeometryMean
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The radial gauge equations and the fibre component eliminate the
averaged radial displacement. The remaining averaged tangential field
then has a single value on the entire inner collar. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace PC3461.Evans.Geometry

abbrev Values := Fin 10 → ℝ
abbrev Response := ℝ → Values

def lapse (t : ℝ) : ℝ := 1 / (2 * Real.sqrt (lapseRatio t))
def cross (t : ℝ) : ℝ := 1 - (1-t)^2

/-- Coordinate components of γ/x in the order τ,ψ,μ,φ. -/
def metric (t μ : ℝ) : Matrix Tangent Tangent ℝ :=
  let b := fibre t
  let c := cross t
  let v := 1-μ^2
  !![-timeCoeff t * t^2 + c^2/b, c, 0, c*μ/2;
     c, b, 0, b*μ/2;
     0, 0, 1/(4*v), 0;
     c*μ/2, b*μ/2, 0, b*μ^2/4 + v/4]

/-- Since ẋ/x=t and ṫ=t(1-t), this is γ̇/x. -/
def metricDot (t μ : ℝ) (i j : Tangent) :=
  t*metric t μ i j + t*(1-t)*deriv (fun z => metric z μ i j) t

theorem dot_fibre (t μ : ℝ) : metricDot t μ 1 1 = t*(2-fibre t) := by
  have h := (hasDerivAt_const t (1:ℝ)).add
    ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).pow 2).const_mul (19/5))
  change t*fibre t + t*(1-t)*deriv fibre t = _
  change HasDerivAt fibre _ t at h
  rw [h.deriv]
  norm_num [fibre]
  ring

theorem lapse_pos {t : ℝ} (ht : t < 1) : 0 < lapse t := by
  have hv := sub_pos.mpr ht
  unfold lapse lapseRatio
  positivity

/-- A displacement preserving radial gauge. The matrix B can be any
angle-independent matrix, in particular −N²γ⁻¹/(t(1-t)). -/
structure Radial (d : ℝ) where
  U : Field
  V : Tangent → Field
  B : ℝ → ℝ → Tangent → Tangent → ℝ
  normal : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    HasDerivAt (fun u => lapse u • U.val u τ μ) 0 t
  mixed : ∀ t ∈ Ioo (0:ℝ) d, ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1, ∀ i,
    HasDerivAt (fun u => (V i).val u τ μ) (∑ j, B t μ i j • U.D j t τ μ) t

variable {d : ℝ}

/-- Lie derivative of the tangential metric divided by x. The radial
component of the generator is relative to ∂u, u = log y. -/
def Radial.lie (g : Radial d) (t τ μ : ℝ) (i j : Tangent) : Profile :=
  metricDot t μ i j • g.U.val t τ μ +
  deriv (fun a => metric t a i j) μ • (g.V 2).val t τ μ +
  ∑ l, (metric t μ l j • (g.V l).D i t τ μ +
         metric t μ i l • (g.V l).D j t τ μ)

theorem Radial.mean_lie (g : Radial d) (t τ μ : ℝ) (i j : Tangent) :
    mean (g.lie t τ μ i j) =
      metricDot t μ i j * mean (g.U.val t τ μ) +
      deriv (fun a => metric t a i j) μ * mean ((g.V 2).val t τ μ) +
      ∑ l, (metric t μ l j * mean ((g.V l).D i t τ μ) +
             metric t μ i l * mean ((g.V l).D j t τ μ)) := by
  simp only [lie, map_add, map_smul, map_sum, smul_eq_mul]

theorem Radial.mean_fibre (g : Radial d) (t τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (g.lie t τ μ 1 1) = t*(2-fibre t)*mean (g.U.val t τ μ) := by
  have h : deriv (fun a => metric t a 1 1) μ = 0 :=
    (hasDerivAt_const μ (fibre t)).deriv
  rw [mean_lie, dot_fibre, h]
  simp only [Field.mean_psi _ _ _ hm, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

private theorem constant {f : ℝ → ℝ} (h : ∀ z ∈ Ioo (0:ℝ) d, HasDerivAt f 0 z)
    {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (hs : s ∈ Ioo (0:ℝ) d) : f t = f s :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) ht hs

/-- It suffices that the invariant fibre component divided by y tends
to zero at each fixed angular latitude and time. -/
def Radial.fibreDecay (g : Radial d) : Prop :=
  ∀ τ, ∀ μ ∈ Ioo (-1:ℝ) 1,
    Tendsto (fun t => mean (g.lie t τ μ 1 1) / t) (𝓝[>] (0:ℝ)) (𝓝 0)

theorem Radial.normal_zero (g : Radial d) (hd : d ≤ 1) (dec : g.fibreDecay)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) d) (τ : ℝ) (μ : ℝ) (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean (g.U.val s τ μ) = 0 := by
  let r := fun z => lapse z * mean (g.U.val z τ μ)
  have h (t : ℝ) (ht : t ∈ Ioo (0:ℝ) d) : HasDerivAt r 0 t := by
    simpa only [r, map_smul, smul_eq_mul, map_zero] using mean_deriv (g.normal t ht τ μ hm)
  have hl : ContinuousAt lapse 0 := by
    unfold lapse
    refine continuousAt_const.div ?_ ?_
    · unfold lapseRatio
      fun_prop
    · exact (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num [lapseRatio]))).ne'
  have h0 := (tendsto_nhdsWithin_of_tendsto_nhds hl (s := Ioi 0)).mul (dec τ μ hm)
  rw [mul_zero] at h0
  have hlim : Tendsto (fun t => (2-fibre t)*r s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply h0.congr'
    filter_upwards [Ioo_mem_nhdsGT (hs.1.trans hs.2)] with t ht
    rw [g.mean_fibre t τ hm, ← constant h ht hs]
    dsimp [r]
    have ht' := ht.1
    field_simp
  have hc : Continuous (fun t => (2-fibre t)*r s) := by unfold fibre; fun_prop
  have he := tendsto_nhds_unique (hc.continuousWithinAt (s := Ioi 0) (x := 0)) hlim
  have hr : r s = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num [fibre])
  exact (mul_eq_zero.mp hr).resolve_left (lapse_pos (hs.2.trans_le hd)).ne'

theorem Radial.tangent_constant (g : Radial d) (hd : d ≤ 1) (dec : g.fibreDecay)
    (i : Tangent) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (hs : s ∈ Ioo (0:ℝ) d)
    (τ : ℝ) (μ : ℝ) (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean ((g.V i).val t τ μ) = mean ((g.V i).val s τ μ) := by
  apply constant _ ht hs
  intro u hu
  have h := mean_deriv (g.mixed u hu τ μ hm i)
  simpa only [map_sum, map_smul, Field.mean_d_zero g.U u (g.normal_zero hd dec hu) _ τ hm,
    smul_zero, Finset.sum_const_zero] using h

theorem Radial.derivative_constant (g : Radial d) (hd : d ≤ 1) (dec : g.fibreDecay)
    (i j : Tangent) {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) d) (hs : s ∈ Ioo (0:ℝ) d)
    (τ : ℝ) {μ : ℝ} (hm : μ ∈ Ioo (-1:ℝ) 1) :
    mean ((g.V i).D j t τ μ) = mean ((g.V i).D j s τ μ) :=
  (g.V i).mean_d_eq t s (g.tangent_constant hd dec i ht hs) j τ hm

#print axioms dot_fibre
#print axioms Radial.mean_lie
#print axioms Radial.mean_fibre
#print axioms Radial.normal_zero
#print axioms Radial.tangent_constant
#print axioms Radial.derivative_constant
end PC3461.Evans.Geometry
