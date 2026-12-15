import EvansCollars
import EvansHandoff
import EvansHorizonSeries
import EvansJunctionRational

/-! Apply the two collar solvers columnwise and assemble both legs.
The exact end values are functions of the trial and its residual. -/
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace PC3461.Evans
open Volterra

variable {b : Side}

/-- Continuity of the normalized coefficients and residual in the sup norm,
plus continuity of the polynomial at the junction with ordinary panels. -/
structure Family (b : Side) where
  p : (s : Rate) → Trial b s
  hT : Continuous (fun s => (p s).T 1)
  hD : Continuous (fun s => (p s).problem.coeff)
  hg : Continuous (fun s => (p s).problem.source)

theorem Family.flow_cont (F : Family b) :
    Continuous fun s => (F.p s).problem.prop := by
  cases b with
  | inner =>
    have hc : Continuous fun s : Rate => k s.val := by unfold k w; fun_prop
    exact Input.continuous_of_flow (fun s => (F.p s).input)
      (fun s => (F.p s).problem)
      (Horizon.scaled_semigroup_continuous _ hc k_pos (fun _ => rfl))
      (fun x y => Input.horizon_dist radius_pos (F.p x).input (F.p y).input)
  | outer =>
    have eq : ∀ x y, (F.p x).input.semigroup = (F.p y).input.semigroup :=
      fun _ _ => BoundedContinuousFunction.ext (fun _ => rfl)
    have c : Continuous fun s => (F.p s).input.semigroup := by
      let s₀ : Rate := ⟨lo,le_rfl,bracket.2.le⟩
      exact (continuous_const (y := (F.p s₀).input.semigroup)).congr (eq s₀)
    exact Input.continuous_of_flow (fun s => (F.p s).input)
      (fun s => (F.p s).problem) c (fun x y => Input.infinity_dist (F.p x).input (F.p y).input)

theorem Family.terminal_cont (F : Family b) :
    Continuous (fun s => (F.p s).endValue) := by
  have hq (s : Rate) : ((F.p s).problem.ratio : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (F.p s).problem.threshold_pos).mpr
    have e : (F.p s).problem.η = Horizon.mass (F.p s).C := by cases b <;> rfl
    rw [(F.p s).limit_eq, e]
    linarith [(margin b).2, (F.p s).hC]
  exact F.hT.add (Data.endpoint_continuous (fun s => (F.p s).problem)
    (by cases b <;> intros <;> rfl) (by cases b <;> intros <;> rfl)
    (fun s => (F.p s).small) (by norm_num : (1:ℝ)/2 < 1) hq
    F.flow_cont F.hD F.hg ⟨1,zero_lt_one,le_rfl⟩)

/-- The two residual cap checks are needed at the endpoints only. -/
structure Route (b : Side) where
  columns : Fin 5 → Family b
  residual : ∀ i s, s.val = lo ∨ s.val = hi →
    Horizon.mass ((columns i).p s).R ≤ residualCap b
  panels : Chain
  convert : Rate → Transfer.Sq
  convert_cont : Continuous convert

def Route.rad (a : Route b) (i : Fin 5) (s : Rate) : ℝ :=
  if s.val = lo ∨ s.val = hi then errorCap b else ((a.columns i).p s).width

theorem Route.bound (a : Route b) (i : Fin 5) (s : Rate) :
    ‖((a.columns i).p s).endValue - ((a.columns i).p s).T 1‖ ≤ a.rad i s := by
  apply ((a.columns i).p s).bound.trans
  unfold rad
  split
  · exact Trial.cap _ (a.residual i s ‹_›)
  · exact le_rfl

def Route.leg (a : Route b) : Leg :=
  launch (fun i s => ((a.columns i).p s).endValue)
    (fun i s => ((a.columns i).p s).T 1) a.rad
    (fun i => (a.columns i).terminal_cont) a.bound a.panels a.convert a.convert_cont

/-- Full jet match from two families of finite trial data with their residuals,
regular-panel arithmetic and the exterior constraint and gauge laws. -/
theorem matched_of_trials (a : Route .inner) (b : Route .outer)
    (hc : Checked a.leg b.leg)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (a.leg.output σ) (b.leg.output σ)) :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ Matched (w σ) (a.leg.output σ) (b.leg.output σ) ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧ Real.exp (σ * (1/σ)) = Real.exp 1 :=
  matched_of_panels hc he

#print axioms Family.flow_cont
#print axioms Family.terminal_cont
#print axioms Route.bound
#print axioms Route.leg
#print axioms matched_of_trials
end PC3461.Evans
