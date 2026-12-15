import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Weighted singular-end Volterra estimate, kerr_evans §4.
With d = n+1, write the remainder as t^d w(t), set r = t u,
D(r) = (B(r)-f(r)M₀)/(r f(r)), g(r) = R(r)/(r^(d+1) f(r)).
The horizon integral for w has weight u^n/v and bounded kernel
exp(M₀ (1/u - 1)/(t v)). No continuity is required at zero. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace PC3461.Evans.Volterra

abbrev J := Ioc (0 : ℝ) 1
abbrev Space (E : Type*) [NormedAddCommGroup E] := J →ᵇ E

def times (x y : J) : J :=
  ⟨x.val * y.val, mul_pos x.property.1 y.property.1,
   (mul_le_of_le_one_right x.property.1.le y.property.2).trans x.property.2⟩

theorem times_cont : Continuous (fun p : J × J => times p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized data, with independent bounds for the propagator, linear
coefficient and inhomogeneous term. -/
structure Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  v : ℝ
  K : ℝ
  η : ℝ
  ρ : ℝ
  hv : 0 < v
  hK : 0 < K
  hη : 0 ≤ η
  hρ : 0 ≤ ρ
  S : J × J → E →L[ℝ] E
  D : J → E →L[ℝ] E
  g : J → E
  cS : Continuous S
  cD : Continuous D
  cg : Continuous g
  bS : ∀ p, ‖S p‖ ≤ K
  bD : ∀ t, ‖D t‖ ≤ η
  bg : ∀ t, ‖g t‖ ≤ ρ

namespace Data
variable (a : Data E)

def body (w : Space E) (t u : J) : E :=
  (u.val ^ a.n / a.v) •
    (a.S (t,u)) (a.D (times t u) (w (times t u)) + a.g (times t u))

def integrand (w : Space E) (t : J) (u : ℝ) : E :=
  if h : u ∈ J then a.body w t ⟨u,h⟩ else 0

theorem body_cont (w : Space E) :
    Continuous (fun p : J × J => a.body w p.1 p.2) := by
  exact ((((continuous_subtype_val.comp continuous_snd).pow a.n).div_const _).smul
    (a.cS.clm_apply (((a.cD.comp times_cont).clm_apply
    (w.continuous.comp times_cont)).add (a.cg.comp times_cont))))

theorem measurable (w : Space E) (t : J) :
    AEStronglyMeasurable (a.integrand w t) (volume.restrict J) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
  rw [continuousOn_iff_continuous_domRestrict]
  convert (a.body_cont w).comp (continuous_const.prodMk continuous_id) using 1
  ext u
  exact dite_eq_left u.property

theorem norm_body (w : Space E) (t u : J) :
    ‖a.body w t u‖ ≤ a.K * (a.η * ‖w‖ + a.ρ) / a.v * u.val ^ a.n := by
  rw [body, norm_smul, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg u.property.1.le _) a.hv.le)]
  have h : ‖a.D (times t u) (w (times t u)) + a.g (times t u)‖ ≤ a.η * ‖w‖ + a.ρ :=
    (norm_add_le _ _).trans (add_le_add
      (((a.D _).le_of_opNorm_le (a.bD _) _).trans
        (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) a.hη)) (a.bg _))
  have hh := ((a.S (t,u)).le_of_opNorm_le (a.bS _) _).trans
    (mul_le_mul_of_nonneg_left h a.hK.le)
  exact (mul_le_mul_of_nonneg_left hh
    (div_nonneg (pow_nonneg u.property.1.le _) a.hv.le)).trans_eq (by ring)

theorem diff_body (w z : Space E) (t u : J) :
    ‖a.body w t u - a.body z t u‖ ≤ a.K * (a.η * dist w z) / a.v * u.val ^ a.n := by
  rw [body, body, ← smul_sub, ← map_sub, add_sub_add_right_eq_sub, ← map_sub,
    norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg u.property.1.le _) a.hv.le)]
  have hd := BoundedContinuousFunction.dist_coe_le_dist (times t u) (f := w) (g := z)
  rw [dist_eq_norm_sub] at hd
  have hh := ((a.D (times t u)).le_of_opNorm_le (a.bD _) _).trans
    (mul_le_mul_of_nonneg_left hd a.hη)
  have h := ((a.S (t,u)).le_of_opNorm_le (a.bS _) _).trans
    (mul_le_mul_of_nonneg_left hh a.hK.le)
  exact (mul_le_mul_of_nonneg_left h
    (div_nonneg (pow_nonneg u.property.1.le _) a.hv.le)).trans_eq (by ring)

private theorem power_int (n : ℕ) (c : ℝ) :
    Integrable (fun u : ℝ => c * u ^ n) (volume.restrict J) :=
  (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 1 |>.1

theorem ae_bound (w : Space E) (t : J) :
    ∀ᵐ u ∂volume.restrict J, ‖a.integrand w t u‖ ≤
      a.K * (a.η * ‖w‖ + a.ρ) / a.v * u ^ a.n := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with u hu
  rw [integrand, dite_eq_left hu]
  exact a.norm_body w t ⟨u,hu⟩

theorem int (w : Space E) (t : J) :
    Integrable (a.integrand w t) (volume.restrict J) :=
  (power_int a.n _).mono' (a.measurable w t) (a.ae_bound w t)

def integral (w : Space E) (t : J) : E :=
  ∫ u in J, a.integrand w t u

theorem continuous_integral (w : Space E) : Continuous (a.integral w) := by
  apply continuous_of_dominated (a.measurable w) (a.ae_bound w) (power_int a.n _)
  filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with u hu
  simp only [integrand, dite_eq_left hu]
  exact (a.body_cont w).comp (continuous_id.prodMk continuous_const)

theorem estimate {n : ℕ} {f : ℝ → E} {c : ℝ}
    (h : ∀ᵐ u ∂volume.restrict J, ‖f u‖ ≤ c * u ^ n) :
    ‖∫ u in J, f u‖ ≤ c / ((n : ℝ) + 1) := by
  have he := MeasureTheory.norm_integral_le_of_norm_le (power_int n c) h
  refine he.trans_eq ?_
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n)]
  ring

theorem norm_integral (w : Space E) (t : J) :
    ‖a.integral w t‖ ≤ (a.K * (a.η * ‖w‖ + a.ρ) / a.v) / ((a.n : ℝ) + 1) :=
  estimate (a.ae_bound w t)

def op (w : Space E) : Space E :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (a.continuous_integral w)
    _ (a.norm_integral w)

theorem op_eq (w : Space E) (t : J) : a.op w t = a.integral w t := rfl

theorem diff_integral [CompleteSpace E] (w z : Space E) (t : J) :
    dist (a.op w t) (a.op z t) ≤ a.η / (((a.n : ℝ) + 1) * a.v / a.K) * dist w z := by
  rw [dist_eq_norm_sub, op_eq, op_eq, integral, integral,
    ← integral_sub (a.int w t) (a.int z t)]
  have h : ∀ᵐ u ∂volume.restrict J, ‖a.integrand w t u - a.integrand z t u‖ ≤
      a.K * (a.η * dist w z) / a.v * u ^ a.n := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := J) measurableSet_Ioc] with u hu
    rw [integrand, integrand, dite_eq_left hu, dite_eq_left hu]
    exact a.diff_body w z t ⟨u,hu⟩
  refine (estimate (f := fun u => a.integrand w t u - a.integrand z t u) h).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def threshold : ℝ := ((a.n : ℝ) + 1) * a.v / a.K

theorem threshold_pos : 0 < a.threshold :=
  div_pos (mul_pos (by positivity) a.hv) a.hK

def ratio : ℝ≥0 := ⟨a.η / a.threshold, div_nonneg a.hη a.threshold_pos.le⟩

theorem contract [CompleteSpace E] (small : a.η < a.threshold) :
    ContractingWith a.ratio a.op := by
  refine ⟨NNReal.coe_lt_one.mp ((div_lt_one a.threshold_pos).mpr small),
    LipschitzWith.of_dist_le_mul ?_⟩
  intro w z
  exact (BoundedContinuousFunction.dist_le (by positivity)).mpr (a.diff_integral w z)

theorem fixed_bound {w : Space E} (small : a.η < a.threshold)
    (hw : Function.IsFixedPt a.op w) : ‖w‖ ≤ a.ρ / (a.threshold - a.η) := by
  have hu : ‖a.op w‖ ≤ (a.η * ‖w‖ + a.ρ) / a.threshold := by
    apply (BoundedContinuousFunction.norm_le
      (div_nonneg (add_nonneg (mul_nonneg a.hη (norm_nonneg w)) a.hρ)
        a.threshold_pos.le)).mpr
    intro t
    refine (a.norm_integral w t).trans_eq ?_
    simp only [threshold, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hw, le_div_iff₀ a.threshold_pos] at hu
  rw [le_div_iff₀ (sub_pos.mpr small)]
  linarith

/-- The normalized singular equation has a unique bounded continuous solution
on (0,1]. The norm estimate is the denominator used by the interval code. -/
theorem unique_remainder [CompleteSpace E] (small : a.η < a.threshold) :
    ∃! w : Space E, (∀ t, w t = a.integral w t) ∧
      ‖w‖ ≤ a.ρ / (a.threshold - a.η) := by
  have hc := a.contract small
  let w := hc.fixedPoint _
  have hw : Function.IsFixedPt a.op w := hc.fixedPoint_isFixedPt
  refine ⟨w, ⟨?_, a.fixed_bound small hw⟩, ?_⟩
  · intro t
    exact congrArg (fun z : Space E => z t) hw.symm
  · rintro z ⟨hz,_⟩
    exact hc.fixedPoint_unique' (BoundedContinuousFunction.ext (fun t => (hz t).symm)) hw

theorem endpoint_error {w : Space E} (small : a.η < a.threshold)
    (hw : ∀ t, w t = a.integral w t) (t : J) :
    ‖(t.val ^ (a.n + 1)) • w t‖ ≤
      t.val ^ (a.n + 1) * (a.ρ / (a.threshold - a.η)) := by
  have hp := pow_nonneg t.property.1.le (a.n + 1)
  rw [norm_smul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((w.norm_coe_le_norm _).trans
    (a.fixed_bound small (BoundedContinuousFunction.ext (fun s => (hw s).symm)))) hp

end Data

/-- Input after removing the zero of the coefficient error and the d+1
zeros of the residual. The propagator only needs a bound at nonnegative times. -/
structure Input (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  K : ℝ
  η : ℝ
  ρ : ℝ
  hK : 0 < K
  hη : 0 ≤ η
  hρ : 0 ≤ ρ
  flow : ℝ → E →L[ℝ] E
  D : J → E →L[ℝ] E
  g : J → E
  cFlow : Continuous flow
  cD : Continuous D
  cg : Continuous g
  bFlow : ∀ τ : ℝ, 0 ≤ τ → ‖flow τ‖ ≤ K
  bD : ∀ t, ‖D t‖ ≤ η
  bg : ∀ t, ‖g t‖ ≤ ρ

namespace Input
variable (a : Input E)

/-- Delay in the constant matrix exponential after r = t u in the horizon kernel. -/
def clock (v : ℝ) (p : J × J) : ℝ := (1 / p.2.val - 1) / (p.1.val * v)

theorem clock_nonneg {v : ℝ} (hv : 0 < v) (p : J × J) : 0 ≤ clock v p :=
  div_nonneg (sub_nonneg.mpr ((one_le_div p.2.property.1).mpr p.2.property.2))
    (mul_pos p.1.property.1 hv).le

theorem clock_cont {v : ℝ} (hv : 0 < v) : Continuous (clock v) :=
  ((continuous_const.div (continuous_subtype_val.comp continuous_snd)
    (fun p => p.2.property.1.ne')).sub continuous_const).div
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
        (fun p => (mul_pos p.1.property.1 hv).ne')

def horizon {v : ℝ} (hv : 0 < v) : Data E where
  n := a.n
  K := a.K
  η := a.η
  ρ := a.ρ
  v := v
  hv := hv
  hK := a.hK
  hη := a.hη
  hρ := a.hρ
  S := fun p => a.flow (clock v p)
  D := a.D
  g := a.g
  cS := a.cFlow.comp (clock_cont hv)
  cD := a.cD
  cg := a.cg
  bS := fun p => a.bFlow _ (clock_nonneg hv p)
  bD := a.bD
  bg := a.bg

/-- The regular singular end has kernel exp(M₀ log(1/u)).
The extra factor t u from the rescaled forcing is at most one. -/
def infinity : Data E where
  n := a.n
  K := a.K
  η := a.η
  ρ := a.ρ
  v := 1
  hv := one_pos
  hK := a.hK
  hη := a.hη
  hρ := a.hρ
  S := fun p => (times p.1 p.2).val • a.flow (-Real.log p.2.val)
  D := a.D
  g := a.g
  cS := (continuous_subtype_val.comp times_cont).smul (a.cFlow.comp
    (((continuous_subtype_val.comp continuous_snd).log (fun p => p.2.property.1.ne')).neg))
  cD := a.cD
  cg := a.cg
  bS := by
    intro p
    rw [norm_smul, Real.norm_of_nonneg (times p.1 p.2).property.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (times p.1 p.2).property.2).trans
      (a.bFlow _ (neg_nonneg.mpr (Real.log_nonpos p.2.property.1.le p.2.property.2)))
  bD := a.bD
  bg := a.bg

theorem horizon_solution [CompleteSpace E] {v : ℝ} (hv : 0 < v)
    (small : a.η < ((a.n : ℝ) + 1) * v / a.K) :
    ∃! w : Space E, (∀ t, w t = (a.horizon hv).integral w t) ∧
      ‖w‖ ≤ a.ρ / (((a.n : ℝ) + 1) * v / a.K - a.η) :=
  (a.horizon hv).unique_remainder small

theorem infinity_solution [CompleteSpace E] (small : a.η < ((a.n : ℝ) + 1) / a.K) :
    ∃! w : Space E, (∀ t, w t = a.infinity.integral w t) ∧
      ‖w‖ ≤ a.ρ / (((a.n : ℝ) + 1) / a.K - a.η) := by
  have h := a.infinity.unique_remainder
  simpa only [Data.threshold, infinity, mul_one] using
    h (by simpa only [Data.threshold, infinity, mul_one] using small)

end Input

#print axioms Data.norm_integral
#print axioms Data.contract
#print axioms Data.unique_remainder
#print axioms Data.endpoint_error
#print axioms Input.horizon_solution
#print axioms Input.infinity_solution

end PC3461.Evans.Volterra
