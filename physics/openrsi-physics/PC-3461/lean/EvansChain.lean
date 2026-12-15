import EvansIntervals
import EvansPanel

/- Compose the local polynomial ODE estimates in any binary tree. Leaves
carry coefficients and a Taylor degree, never an assumed exact transfer.
The chosen parenthesization controls the propagated enclosure radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Matrix
noncomputable section
namespace PC3461.Evans
open Transfer

abbrev Rate := Icc lo hi

inductive Chain where
  | step : Panel Rate → Chain
  | next : Chain → Chain → Chain

/-- In a node 'next a b', the solution traverses a first and b second. -/
def Chain.value : Chain → Rate → Sq
  | .step p => p.value
  | .next a b => fun s => b.value s * a.value s

def Chain.box : Chain → Rate → Enclosure 20 20
  | .step p => fun s => ⟨p.center s, Matrix.of fun _ _ => p.error s⟩
  | .next a b => fun s => (b.box s).mul (a.box s)

theorem Chain.continuous (p : Chain) : Continuous p.value := by
  induction p with
  | step p => exact p.continuous
  | next a b ha hb => exact Continuous.matrix_mul hb ha

theorem Chain.bound (p : Chain) (s : Rate) : (p.box s).Contains (p.value s) := by
  induction p with
  | step p => exact p.bound s
  | next a b ha hb => exact Enclosure.product hb ha

/-- The endpoint plane in scaled variables at the start of the regular
panels and the final conversion back to the unweighted junction jet.
Only the singular-end initial error is assumed here. -/
structure Leg where
  start : Rate → Plane
  startBox : Rate → Enclosure 20 5
  start_cont : Continuous start
  init : ∀ s, (startBox s).Contains (start s)
  panels : Chain
  convert : Rate → Sq
  convert_cont : Continuous convert

def clamp := projIcc lo hi bracket.2.le

def Leg.output (a : Leg) (s : ℝ) : Plane :=
  a.convert (clamp s) * a.panels.value (clamp s) * a.start (clamp s)

def Leg.box (a : Leg) (s : ℝ) : Enclosure 20 5 :=
  ((Enclosure.point (a.convert (clamp s))).mul
    (a.panels.box (clamp s))).mul (a.startBox (clamp s))

theorem Leg.continuous (a : Leg) : Continuous a.output := by
  have hc : Continuous clamp := continuous_projIcc
  exact ((a.convert_cont.matrix_mul a.panels.continuous).matrix_mul a.start_cont).comp hc

theorem Leg.bound (a : Leg) (s : ℝ) : (a.box s).Contains (a.output s) :=
  Enclosure.product (Enclosure.product (Enclosure.point_contains _)
    (a.panels.bound _)) (a.init _)

def Checked (a b : Leg) : Prop :=
  (a.box lo).Fits boxLo Xcol ∧ (b.box lo).Fits boxLo Ycol ∧
  (a.box hi).Fits boxHi Xcol ∧ (b.box hi).Fits boxHi Ycol

theorem propagated {a b : Leg} (hc : Checked a b) :
    RadialBounds a.output b.output where
  inner := a.continuous.continuousOn
  outer := b.continuous.continuousOn
  lower := ⟨Enclosure.fits_bound (a.bound lo) hc.1,
    Enclosure.fits_bound (b.bound lo) hc.2.1⟩
  upper := ⟨Enclosure.fits_bound (a.bound hi) hc.2.2.1,
    Enclosure.fits_bound (b.bound hi) hc.2.2.2⟩

/-- With the finite panel tests and the two end laws, some frequency in the
strict bracket has a nonzero common class of full jets modulo gauge. -/
theorem matched_of_panels {a b : Leg} (hc : Checked a b)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ (a.output σ) (b.output σ)) :
    ∃ σ ∈ Ioo lo hi, 0 < σ ∧ Matched (w σ) (a.output σ) (b.output σ) ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧ Real.exp (σ * (1/σ)) = Real.exp 1 :=
  kerr_matching (propagated hc) he

#print axioms Chain.continuous
#print axioms Chain.bound
#print axioms Leg.continuous
#print axioms Leg.bound
#print axioms propagated
#print axioms matched_of_panels
end PC3461.Evans
