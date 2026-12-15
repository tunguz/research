import EvansVolterra
import Mathlib.Tactic.FunProp

/-! Parameter continuity of the singular-end Volterra solution. The parameter
space is arbitrary. We use the supremum norm on the coefficient functions,
so the kernel need not extend continuously to the boundary t u = 0. -/

open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [TopologicalSpace X]

namespace Data

/-- Propagator, coefficient and forcing viewed in the supremum norm. -/
def prop (a : Data E) : (J × J) →ᵇ (E →L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ a.cS _ a.bS

def coeff (a : Data E) : J →ᵇ (E →L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ a.cD _ a.bD

def source (a : Data E) : J →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ a.cg _ a.bg

/-- Uniform perturbation of the integrand before the weight uⁿ/v. -/
def changeBound (a b : Data E) (w : Space E) : ℝ :=
  dist a.prop b.prop * (b.η * ‖w‖ + b.ρ) +
    dist a.prop 0 * (dist a.coeff b.coeff * ‖w‖ + dist a.source b.source)

theorem changeBound_nonneg (a b : Data E) (w : Space E) :
    0 ≤ a.changeBound b w := by
  have h := b.hη
  have h' := b.hρ
  unfold changeBound
  positivity

theorem change_body (a b : Data E) (hn : a.n = b.n) (hv : a.v = b.v)
    (w : Space E) (t u : J) :
    ‖a.body w t u - b.body w t u‖ ≤ a.changeBound b w / b.v * u.val ^ b.n := by
  let r := times t u
  let P := a.S (t,u)
  let Q := b.S (t,u)
  let F := a.D r (w r) + a.g r
  let G := b.D r (w r) + b.g r
  have g : ‖G‖ ≤ b.η * ‖w‖ + b.ρ :=
    (norm_add_le _ _).trans (add_le_add
      (((b.D _).le_of_opNorm_le (b.bD _) _).trans
        (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) b.hη)) (b.bg _))
  have d : ‖F-G‖ ≤ dist a.coeff b.coeff * ‖w‖ + dist a.source b.source := by
    have hd : dist (a.D r) (b.D r) ≤ dist a.coeff b.coeff :=
      BoundedContinuousFunction.dist_coe_le_dist (f := a.coeff) (g := b.coeff) r
    have hg : dist (a.g r) (b.g r) ≤ dist a.source b.source :=
      BoundedContinuousFunction.dist_coe_le_dist (f := a.source) (g := b.source) r
    rw [dist_eq_norm_sub] at hd hg
    have he : F-G = (a.D r - b.D r) (w r) + (a.g r - b.g r) := by
      simp only [F, G, sub_apply]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ hg)
    exact ((a.D r-b.D r).le_of_opNorm_le hd _).trans
      (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) dist_nonneg)
  have raw : ‖P F - Q G‖ ≤ a.changeBound b w := by
    have hp : dist P Q ≤ dist a.prop b.prop :=
      BoundedContinuousFunction.dist_coe_le_dist (f := a.prop) (g := b.prop) (t,u)
    have hz : dist P 0 ≤ dist a.prop 0 :=
      BoundedContinuousFunction.dist_coe_le_dist (f := a.prop) (g := 0) (t,u)
    rw [dist_eq_norm_sub] at hp
    rw [dist_zero_right] at hz
    have he : P F - Q G = (P-Q) G + P (F-G) := by
      simp only [map_sub, sub_apply]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((P-Q).le_of_opNorm_le hp G).trans
        (mul_le_mul_of_nonneg_left g dist_nonneg)
    · exact (P.le_of_opNorm_le hz _).trans
        (mul_le_mul_of_nonneg_left d dist_nonneg)
  rw [body, body, hn, hv, ← smul_sub, norm_smul, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg u.property.1.le _) b.hv.le)]
  exact (mul_le_mul_of_nonneg_left raw
    (div_nonneg (pow_nonneg u.property.1.le _) b.hv.le)).trans_eq (by ring)


theorem change_op (a b : Data E) (hn : a.n = b.n) (hv : a.v = b.v)
    (w : Space E) :
    dist (a.op w) (b.op w) ≤ (a.changeBound b w / b.v) / ((b.n : ℝ) + 1) := by
  apply (BoundedContinuousFunction.dist_le
    (div_nonneg (div_nonneg (a.changeBound_nonneg b w) b.hv.le) (by positivity))).mpr
  intro t
  rw [dist_eq_norm_sub, op_eq, op_eq, integral, integral, ← integral_sub (a.int w t) (b.int w t)]
  apply estimate
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with u hu
  rw [integrand, integrand, dite_eq_left hu, dite_eq_left hu]
  exact a.change_body b hn hv w t ⟨u,hu⟩

variable [CompleteSpace E]

def solution (a : Data E) (small : a.η < a.threshold) : Space E :=
  (a.contract small).fixedPoint _

theorem solution_eq (a : Data E) (small : a.η < a.threshold) :
    a.op (a.solution small) = a.solution small :=
  (a.contract small).fixedPoint_isFixedPt

/-- Stability under a change of data with a common weight. Only the new
operator needs a specified contraction margin in this estimate. -/
theorem change_solution (a b : Data E)
    (ha : a.η < a.threshold) (hb : b.η < b.threshold)
    (hn : a.n = b.n) (hv : a.v = b.v)
    {q : ℝ} (hq : q < 1) (hqa : (a.ratio : ℝ) ≤ q) :
    dist (a.solution ha) (b.solution hb) ≤
      a.changeBound b (b.solution hb) / b.v / ((b.n : ℝ) + 1) / (1-q) := by
  rw [dist_comm]
  refine ((a.contract ha).dist_fixedPoint_le (b.solution hb)).trans ?_
  refine (div_le_div_of_nonneg_left dist_nonneg (sub_pos.mpr hq)
    (sub_le_sub_left hqa 1)).trans ?_
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hq).le
  rw [dist_comm]
  simpa only [b.solution_eq hb] using a.change_op b hn hv (b.solution hb)

/-- Supremum-norm continuity of the normalized remainder. Neither a uniform
forcing bound nor continuity of the majorant constants is required. -/
theorem solution_continuous (a : X → Data E)
    (hn : ∀ x y, (a x).n = (a y).n) (hv : ∀ x y, (a x).v = (a y).v)
    (hs : ∀ x, (a x).η < (a x).threshold)
    {q : ℝ} (hq : q < 1) (hr : ∀ x, ((a x).ratio : ℝ) ≤ q)
    (hS : Continuous fun x ↦ (a x).prop)
    (hD : Continuous fun x ↦ (a x).coeff)
    (hg : Continuous fun x ↦ (a x).source) :
    Continuous fun x ↦ (a x).solution (hs x) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  let b := a y
  let w := b.solution (hs y)
  let B : X → ℝ := fun x ↦
    (a x).changeBound b w / b.v / ((b.n : ℝ) + 1) / (1-q)
  have cb : Continuous B := by
    unfold B changeBound
    apply Continuous.div_const
    apply Continuous.div_const
    apply Continuous.div_const
    exact ((hS.dist continuous_const).mul continuous_const).add ((hS.dist continuous_const).mul
      (((hD.dist continuous_const).mul continuous_const).add (hg.dist continuous_const)))
  have be : B y = 0 := by
    simp only [B, changeBound, b, dist_self, zero_mul, mul_zero, zero_add, zero_div]
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (fun x ↦ (a x).change_solution b (hs x) (hs y) (hn x y) (hv x y) hq (hr x))
  exact be ▸ (cb.tendsto y)

theorem endpoint_continuous (a : X → Data E)
    (hn : ∀ x y, (a x).n = (a y).n) (hv : ∀ x y, (a x).v = (a y).v)
    (hs : ∀ x, (a x).η < (a x).threshold)
    {q : ℝ} (hq : q < 1) (hr : ∀ x, ((a x).ratio : ℝ) ≤ q)
    (hS : Continuous fun x ↦ (a x).prop)
    (hD : Continuous fun x ↦ (a x).coeff)
    (hg : Continuous fun x ↦ (a x).source) (t : J) :
    Continuous fun x ↦ (a x).solution (hs x) t :=
  (solution_continuous a hn hv hs hq hr hS hD hg).eval_const t

end Data

namespace Input

/-- Only nonnegative times enter either of the two propagators. -/
def semigroup (a : Input E) : Ici (0 : ℝ) →ᵇ (E →L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici (0 : ℝ) ↦ a.flow t.val)
    (a.cFlow.comp continuous_subtype_val) _ (fun t ↦ a.bFlow _ t.property)

def coeff (a : Input E) : J →ᵇ (E →L[ℝ] E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ a.cD _ a.bD

def sourceMap (a : Input E) : J →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ a.cg _ a.bg

theorem horizon_dist {v : ℝ} (hv : 0 < v) (a b : Input E) :
    dist (a.horizon hv).prop (b.horizon hv).prop ≤ dist a.semigroup b.semigroup := by
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro p
  exact BoundedContinuousFunction.dist_coe_le_dist (f := a.semigroup) (g := b.semigroup)
    ⟨clock v p, clock_nonneg hv p⟩

theorem infinity_dist (a b : Input E) :
    dist a.infinity.prop b.infinity.prop ≤ dist a.semigroup b.semigroup := by
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro p
  let u := -Real.log p.2.val
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos p.2.property.1.le p.2.property.2)
  change dist ((times p.1 p.2).val • a.flow u) ((times p.1 p.2).val • b.flow u) ≤ _
  rw [dist_eq_norm_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (times p.1 p.2).property.1.le,
    ← dist_eq_norm_sub]
  refine (mul_le_of_le_one_left dist_nonneg (times p.1 p.2).property.2).trans ?_
  exact BoundedContinuousFunction.dist_coe_le_dist (f := a.semigroup) (g := b.semigroup) ⟨u,hu⟩

theorem continuous_of_flow (a : X → Input E) (b : X → Data E)
    (hF : Continuous fun x ↦ (a x).semigroup)
    (h : ∀ x y, dist (b x).prop (b y).prop ≤ dist (a x).semigroup (a y).semigroup) :
    Continuous fun x ↦ (b x).prop := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun x ↦ h x y)
    (tendsto_iff_dist_tendsto_zero.mp (hF.tendsto y))

variable [CompleteSpace E]

/-- Parameter continuity on the horizon side with a fixed radial scale v. -/
theorem horizon_continuous (a : X → Input E) {v : ℝ} (hv : 0 < v)
    (hn : ∀ x y, (a x).n = (a y).n)
    (hs : ∀ x, (a x).η < ((↑(a x).n : ℝ)+1) * v / (a x).K)
    {q : ℝ} (hq : q < 1) (hr : ∀ x, (a x).η / (((↑(a x).n : ℝ)+1) * v / (a x).K) ≤ q)
    (hF : Continuous fun x ↦ (a x).semigroup)
    (hD : Continuous fun x ↦ (a x).coeff)
    (hg : Continuous fun x ↦ (a x).sourceMap) :
    Continuous fun x ↦ ((a x).horizon hv).solution (hs x) := by
  apply Data.solution_continuous (fun x ↦ (a x).horizon hv) hn (fun _ _ ↦ rfl) hs hq hr _ hD hg
  exact continuous_of_flow a _ hF (fun x y ↦ horizon_dist hv (a x) (a y))

/-- Parameter continuity for the regular singular endpoint. -/
theorem infinity_continuous (a : X → Input E)
    (hn : ∀ x y, (a x).n = (a y).n)
    (hs : ∀ x, (a x).η < ((↑(a x).n : ℝ)+1) / (a x).K)
    {q : ℝ} (hq : q < 1) (hr : ∀ x, (a x).η / (((↑(a x).n : ℝ)+1) / (a x).K) ≤ q)
    (hF : Continuous fun x ↦ (a x).semigroup)
    (hD : Continuous fun x ↦ (a x).coeff)
    (hg : Continuous fun x ↦ (a x).sourceMap) :
    Continuous fun x ↦ (a x).infinity.solution
      (by simpa only [Data.threshold, infinity, mul_one] using hs x) := by
  refine Data.solution_continuous (fun x ↦ (a x).infinity) hn (fun _ _ ↦ rfl) _ hq ?_ ?_ hD hg
  · intro x
    change (a x).η / (((↑(a x).n : ℝ)+1) * 1 / (a x).K) ≤ q
    rw [mul_one]
    exact hr x
  · exact continuous_of_flow a _ hF (fun x y ↦ infinity_dist (a x) (a y))

end Input

#print axioms Data.change_body
#print axioms Data.change_op
#print axioms Data.solution_eq
#print axioms Data.change_solution
#print axioms Data.solution_continuous
#print axioms Data.endpoint_continuous
#print axioms Input.horizon_dist
#print axioms Input.infinity_dist
#print axioms Input.horizon_continuous
#print axioms Input.infinity_continuous
end PC3461.Evans.Volterra
end
