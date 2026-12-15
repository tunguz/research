import EvansChartEinstein
import EvansGrowingField

/-! State the reduction and the growing solution using ordinary functions
of five real coordinates. The Kerr background is independent of the
spectral parameter. Values outside the open chart have no geometric use. -/
open Set Matrix Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Symbol

def kerrChart (x : Idx → ℝ) : Square := by
  classical
  let y := if x ∈ chartInterior then x 4 else 1
  let m := if x ∈ chartInterior then x 2 else 0
  exact Matrix.of fun i j =>
    Kerr.metric Kerr.mass Kerr.spin (Kerr.R y) m (Kerr.jac y i) (Kerr.jac y j)

theorem kerrChart_eq (s : Rate) (x : Idx → ℝ) :
    kerrChart x = kerrPullback (chartPoint s x) := by
  by_cases h : x ∈ chartInterior <;> simp [kerrChart,kerrPullback,chartPoint,h]

theorem kerrChart_unit (s : Rate) (x : Idx → ℝ) : IsUnit (kerrChart x) := by
  rw [kerrChart_eq s,← kerr_background]
  exact (metricUnit _).isUnit

def chartLift (s : Rate) (h : MetricField) (x : Idx → ℝ) :=
  h (x 0) (chartPoint s x)

def solvesEinstein (H : (Idx → ℝ) → Square) : Prop :=
  ∀ x ∈ chartInterior, ∀ i j : Idx,
    let F := fun ε : ℝ => chartEinstein (fun z => kerrChart z + ε • H z) i j x
    F 0 = 0 ∧ HasDerivAt F 0 0

def atPoint (τ : ℝ) (p : Domain) : Idx → ℝ := ![τ,0,p.m,0,p.r]

theorem atPoint_mem (τ : ℝ) (p : Domain) : atPoint τ p ∈ chartInterior := ⟨p.hr,p.hm⟩

theorem atPoint_eq (s : Rate) (τ : ℝ) (p : Domain) (hw : p.w = w s) :
    chartPoint s (atPoint τ p) = p := by
  simp only [chartPoint,dite_eq_left (atPoint_mem τ p)]
  rcases p with ⟨⟨r,u,m⟩,hr,hu,hm⟩
  change u = w s at hw
  subst u
  rfl

theorem solves_iff (s : Rate) (h : MetricField) :
    solvesEinstein (chartLift s h) ↔
      ∀ τ (p : Domain), p.w = w s → kerrEquation h τ p := by
  have he (x) (hx : x ∈ chartInterior) (i j : Idx) (ε : ℝ) :
      chartEinstein (fun z => kerrChart z + ε • chartLift s h z) i j x =
      Einstein (fun t p => kerrPullback p + ε • h t p) i j (x 0) (chartPoint s x) := by
    simp only [kerrChart_eq s,chartLift]
    exact chartEinstein_eq s (fun t p => kerrPullback p + ε • h t p) i j hx
  constructor
  · intro H τ p hw i j
    have ha := H (atPoint τ p) (atPoint_mem τ p) i j
    simp only [he _ (atPoint_mem τ p),atPoint_eq s τ p hw] at ha
    exact ha
  · intro H x hx i j
    simp only [he x hx]
    exact H (x 0) (chartPoint s x) (chartPoint_eq s hx).2.2 i j

/-- The entire equation for arbitrary C² profiles in the chosen harmonic,
with ordinary coordinate derivatives on the left hand side. -/
theorem chart_einstein_iff (s : Rate) {Q : ℝ → Fin 10 → ℝ}
    (hQ : ContDiffOn ℝ 2 Q (Ioi 0)) :
    solvesEinstein (chartLift s (harmonicField (w s) Q)) ↔
      (∀ y : ℝ, 0 < y → profileError (w s) Q y = 0) ∧
      (∀ y : ℝ, 0 < y → constraintMatrix y (w s) *ᵥ profileJet Q y = 0) := by
  have hw : 0 < w s := by linarith [(Arb.w_bounds s).1]
  rw [solves_iff,einstein_iff hw hQ]

#print axioms kerrChart_unit
#print axioms solves_iff
#print axioms chart_einstein_iff
end PC3461.Evans.Symbol
