import AxisEstimate
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Integral

/- Holomorphy of the two forward integral equations. Integrate in a
   closed convex subspace of the Banach space of continuous maps, then
   pass to the uniform limit of iterates in the same closed subspace. -/
open Set Metric MeasureTheory Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Volterra

variable {r k : ℝ} {F : Field}

abbrev OnDisk (r : ℝ) := C(↥(closedBall (0:ℂ) r), E)

open Classical in
def extend (w : OnDisk r) (x : ℂ) : E :=
  if h : x ∈ closedBall (0:ℂ) r then w ⟨x,h⟩ else 0

theorem on_disk (w : OnDisk r) {x : ℂ} (hx : x ∈ closedBall 0 r) :
    extend w x = w ⟨x,hx⟩ := by simp [extend, hx]

def hol (r : ℝ) : Set (OnDisk r) :=
  {w | DifferentiableOn ℂ (extend w) (ball 0 r)}

theorem hol_closed (r : ℝ) : IsClosed (hol r) := by
  rw [isClosed_iff_frequently]
  intro u hu
  have : NeBot (𝓝[hol r] u) := frequently_mem_iff_neBot.mp hu
  have ht : TendstoUniformlyOn (fun v : OnDisk r => extend v) (extend u)
      (𝓝[hol r] u) (ball 0 r) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hε)] with v hv x hx
    rw [on_disk _ (ball_subset_closedBall hx),on_disk _ (ball_subset_closedBall hx)]
    exact (ContinuousMap.dist_apply_le_dist _).trans_lt (by rwa [dist_comm])
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (eventually_mem_nhdsWithin) isOpen_ball

theorem hol_convex (r : ℝ) : Convex ℝ (hol r) := by
  intro u hu v hv a b _ _ _
  change DifferentiableOn ℂ (extend u) _ at hu
  change DifferentiableOn ℂ (extend v) _ at hv
  have h : DifferentiableOn ℂ (fun x => (a:ℂ) • extend u x + (b:ℂ) • extend v x)
      (ball 0 r) := (hu.const_smul (a:ℂ)).add (hv.const_smul (b:ℂ))
  apply h.congr
  intro x hx
  have hxc := ball_subset_closedBall hx
  rw [on_disk _ hxc,on_disk _ hxc,on_disk _ hxc]
  ext i
  simp [Complex.real_smul]

variable {hr : 0 ≤ r}

def bundle (H : Rule r k F) (u : Ball (disk r hr)) : C(ℝ, OnDisk r) :=
  (⟨fun zx : ℝ × ↥(closedBall (0:ℂ) r) => fun i => integrand F u i zx.2 zx.1,
    continuous_pi fun i => (integrand_cont H u i).comp continuous_swap⟩ :
    C(ℝ × ↥(closedBall (0:ℂ) r),E)).curry

theorem step_eq (H : Rule r k F) (u : Ball (disk r hr)) :
    (step H u).val = ∫ z in Ioc (0:ℝ) 1, bundle H u z := by
  have hi : IntegrableOn (bundle H u) (Ioc (0:ℝ) 1) :=
    ((bundle H u).continuous.intervalIntegrable 0 1).1
  apply ContinuousMap.ext
  intro x
  funext i
  let L : OnDisk r →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousMap.evalCLM ℝ x)
  change (∫ z in (0:ℝ)..1, integrand F u i x z) =
    L (∫ z in Ioc (0:ℝ) 1, bundle H u z)
  rw [intervalIntegral.integral_of_le zero_le_one, ← L.integral_comp_comm hi]
  rfl

def RegularRule (r : ℝ) (F : Field) : Prop :=
  ∀ (x : ℂ) (t : ℂ → ℂ) (v : ℂ → E), DifferentiableAt ℂ t x →
    DifferentiableAt ℂ v x → ‖t x‖ ≤ r → ‖v x‖ ≤ 1 → ∀ i,
    DifferentiableAt ℂ (fun w => F (t w) w (v w) i) x

theorem radial_lt (z : ℝ) {x : ℂ} (hx : x ∈ ball 0 r) :
    theta z • x ∈ ball 0 r := by
  have h : theta z ∈ Icc (0:ℝ) 1 := (projIcc 0 1 zero_le_one z).property
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans_lt (mem_ball_zero_iff.mp hx)

theorem disk_sample (i : Fin 4) (z : ℝ) (x : (disk r hr).D) :
    (sample (disk r hr) i x z).val = theta z • x.val := by
  have hb : base (disk r hr) i = 0 := by simp [base, disk]
  change (1 - theta z) • base (disk r hr) i + theta z • x.val = _
  rw [hb,smul_zero,zero_add]

theorem bundle_hol (H : Rule r k F) (R : RegularRule r F) (u : Ball (disk r hr))
    (hu : u.val ∈ hol r) (z : ℝ) : bundle H u z ∈ hol r := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro i
  let t : ℂ → ℂ := fun y => theta z • y
  have ht : DifferentiableAt ℂ t x := differentiableAt_id.const_smul (theta z)
  have hxt : t x ∈ ball 0 r := radial_lt z hx
  have hxr := ball_subset_closedBall hxt
  have hxt' : ‖extend u.val (t x)‖ ≤ 1 := by
    rw [on_disk u.val hxr]
    exact in_ball u _
  have hu' : DifferentiableOn ℂ (extend u.val) (ball 0 r) := hu
  have htu := (hu'.differentiableAt (isOpen_ball.mem_nhds hxt)).comp x ht
  have hi := R x t _ ht htu (mem_closedBall_zero_iff.mp hxr) hxt' i
  apply (hi.const_mul (weight i z : ℂ)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have hy' := ball_subset_closedBall hy
  have hty : t y ∈ closedBall 0 r := ball_subset_closedBall (radial_lt z hy)
  rw [on_disk _ hy']
  let y' : (disk r hr).D := ⟨y,hy'⟩
  change (weight i z:ℂ) * F (sample _ i y' z).val (y-0) (u.val (sample _ i y' z)) i =
    (weight i z:ℂ) * F (t y) y (extend u.val (t y)) i
  have he : sample (disk r hr) i y' z = ⟨t y,hty⟩ := Subtype.ext (disk_sample _ _ _)
  rw [he, on_disk u.val hty, sub_zero]
  rfl

theorem step_hol (H : Rule r k F) (R : RegularRule r F) (u : Ball (disk r hr))
    (hu : u.val ∈ hol r) : (step H u).val ∈ hol r := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  rw [step_eq]
  exact (hol_convex r).integral_mem (hol_closed r)
    (Eventually.of_forall (bundle_hol H R u hu)) ((bundle H u).continuous.intervalIntegrable 0 1).1

theorem solution_hol (H : Rule r k F) (R : RegularRule r F) {u : Ball (disk r hr)}
    (hu : IntegralSolution F u) : DifferentiableOn ℂ (extend u.val) (ball 0 r) := by
  let B := disk r hr
  let : CompleteSpace (Ball B) := isClosed_closedBall.isComplete.completeSpace_coe
  let zero : Ball B := ⟨0,mem_closedBall_self zero_le_one⟩
  let : Nonempty (Ball B) := ⟨zero⟩
  have hc := contract B H
  have hp : Function.IsFixedPt (step H) u := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact funext fun i => (hu x i).symm
  have ht := hc.tendsto_iterate_fixedPoint zero
  rw [← hc.fixedPoint_unique hp] at ht
  have hv : Continuous (fun p : Ball B => p.val) := continuous_subtype_val
  have ht2 : Tendsto (fun n : ℕ => ((step H)^[n] zero).val) atTop (𝓝 u.val) := (hv.tendsto u).comp ht
  refine (hol_closed r).mem_of_tendsto ht2 ?_
  apply Eventually.of_forall
  intro n
  change ((step H)^[n] zero).val ∈ hol r
  induction n with
  | zero =>
    apply (differentiableOn_const (0:E)).congr
    intro x hx
    rw [on_disk ((step H)^[0] zero).val (ball_subset_closedBall hx)]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_hol H R _ ih

private theorem diff4 {x : ℂ} {a b c d : ℂ → ℂ}
    (ha : DifferentiableAt ℂ a x) (hb : DifferentiableAt ℂ b x)
    (hc : DifferentiableAt ℂ c x) (hd : DifferentiableAt ℂ d x) (i : Fin 4) :
    DifferentiableAt ℂ (fun w => ![a w,b w,c w,d w] i) x := by
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem reg_diff (g a d : ℂ) : RegularRule (1/1024) (regular g a d) := by
  intro x t v ht hv htx hvx i
  have hd : DifferentiableAt ℂ (fun z => (1-2*(6*(2*v z 0)+ -2)*t z)⁻¹) x :=
    DifferentiableAt.inv (by fun_prop) (guard htx hvx)
  simp only [regular]
  apply diff4 <;> fun_prop

theorem div_diff (g a m : ℂ) : RegularRule (1/256) (divided g a m) := by
  intro x t v ht hv htx hvx i
  have hd : DifferentiableAt ℂ (fun z => (1-2*(6*v z 0 + -2)*t z)⁻¹) x :=
    DifferentiableAt.inv (by fun_prop) (divided_guard htx hvx)
  simp only [divided]
  apply diff4 <;> fun_prop

theorem analytic_regular {g a d : ℂ} (h : Jet g a d) :
    ∃! u : Ball (disk (1/1024) (by norm_num)),
      IntegralSolution (regular g a d) u ∧ AnalyticOnNhd ℂ (extend u.val) (ball 0 (1/1024)) := by
  obtain ⟨u,hu,hU⟩ := regular_forward h
  exact ⟨u,⟨hu,(solution_hol (regular_rule h) (reg_diff _ _ _) hu).analyticOnNhd
    isOpen_ball⟩,fun v hv => hU v hv.1⟩

theorem analytic_divided {g a m : ℂ} (h : Small g a m) :
    ∃! u : Ball (disk (1/256) (by norm_num)),
      IntegralSolution (divided g a m) u ∧ AnalyticOnNhd ℂ (extend u.val) (ball 0 (1/256)) := by
  obtain ⟨u,hu,hU⟩ := divided_forward h
  exact ⟨u,⟨hu,(solution_hol (divided_rule h) (div_diff _ _ _) hu).analyticOnNhd
    isOpen_ball⟩,fun v hv => hU v hv.1⟩

#print axioms hol_closed
#print axioms hol_convex
#print axioms step_eq
#print axioms step_hol
#print axioms solution_hol
#print axioms analytic_regular
#print axioms analytic_divided
end PC3461.Projection.Volterra
