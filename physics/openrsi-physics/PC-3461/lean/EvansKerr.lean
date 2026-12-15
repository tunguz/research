import EvansArbRegular
import EvansArbOuter
import EvansInner
import EvansGeometrySmooth
import EvansEinsteinConfiguration

/-! Instantiate all ten end columns on the closed bracket. The singular
solutions and their continuous terminal values are constructed in Lean.
Remaining inputs to matching are the concrete residual and transfer
bounds, the regular panels and the geometric exterior identities. -/
open Set Filter Topology Matrix
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace PC3461.Evans
open Volterra

def basisColumn (i : Fin 5) : Amplitude := fun j => if j = i then 1 else 0

def horizonColumn (i : Fin 5) : Arb.PolynomialInput .inner :=
  (Horizon.inner_degree (Horizon.place (basisColumn i))).choose

def infinityColumn (i : Fin 5) : Arb.PolynomialInput .outer :=
  (Arb.outer_degree (basisColumn i)).choose

def column : (b : Side) → Fin 5 → Arb.PolynomialInput b
  | .inner => horizonColumn
  | .outer => infinityColumn

theorem column_cont (b : Side) (i : Fin 5) :
    Continuous (fun s => ((column b i).trial s).endValue) :=
  (column b i).continuous

/-- No supplied trial, contraction bound, exact initial error, or solution at
either singular end. This solution reaches precisely the value used by launch. -/
theorem horizon_solution (i : Fin 5) (s : Rate) :
    let p := horizonColumn i
    ∃ Y : ℝ → Horizon.Jet,
      Y 0 = Horizon.Irregular.pr (Horizon.place (basisColumn i)) ∧
      Y 1 = (p.trial s).endValue ∧ ContDiffOn ℝ ∞ Y (Ico 0 1) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - p.T s t.val‖ ≤ t.val^130 * (p.trial s).width) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/(radius*t.val^2)) • Horizon.rhs (Horizon.scaledK (k s))
          (fun x => Arb.f .inner s x.val) (Arb.C .inner s) t (Y t.val)) t.val) := by
  have h := (Horizon.inner_degree (Horizon.place (basisColumn i))).choose_spec
  obtain ⟨Y,h0,h1,hr,_,hc,hb,hd⟩ := (horizonColumn i).regular h.1 s
  exact ⟨Y,h0.trans (h.2.1 s),h1,hr,hc,hb,hd⟩

theorem infinity_solution (i : Fin 5) (s : Rate) :
    let p := infinityColumn i
    ∃ Y : ℝ → Horizon.Jet, Y 1 = (p.trial s).endValue ∧
      Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (Arb.outerInitial (basisColumn i) s)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - p.T s t.val‖ ≤ t.val^116 * (p.trial s).width) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/t.val) • Horizon.rhs (-Infinity.M₀)
          (fun x => Arb.f .outer s x.val) (Arb.C .outer s) t (Y t.val)) t.val) := by
  have h := (Arb.outer_degree (basisColumn i)).choose_spec
  obtain ⟨Y,h1,h0,hc,hb,hd⟩ := ((infinityColumn i).trial s).solution
  exact ⟨Y,h1,by rw [← h.2.1 s]; exact h0,hc,hb,hd⟩

/-- The end data are fixed. The required numerical bounds involve only
the two rates, the two ends and the five columns per end. -/
def SmallResiduals (b : Side) : Prop :=
  ∀ i (s : Rate), s.val = lo ∨ s.val = hi →
    Horizon.mass ((column b i).R s) ≤ residualCap b

structure Ordinary where
  panels : Chain
  convert : Rate → Transfer.Sq
  continuous : Continuous convert

def route {b : Side} (h : SmallResiduals b) (a : Ordinary) : Route b where
  columns i := (column b i).family
  residual i s hs := h i s hs
  panels := a.panels
  convert := a.convert
  convert_cont := a.continuous

theorem kerr_crossing (h : SmallResiduals .inner) (j : SmallResiduals .outer)
    (a b : Ordinary) (hc : Checked (route h a).leg (route j b).leg)
    (he : ∀ σ ∈ Ioo lo hi, ExteriorEnds σ ((route h a).leg.output σ)
      ((route j b).leg.output σ)) :
    ∃ σ : ℝ, ∃ hσ : σ ∈ Ioo lo hi, 0 < σ ∧
      354584/1000 < 1/σ ∧ 1/σ < 354585/1000 ∧
      ∃ u v g : Amplitude, u ≠ 0 ∧ v ≠ 0 ∧
        (route h a).leg.output σ *ᵥ u + (route j b).leg.output σ *ᵥ v +
          Junction.gauge (w σ) *ᵥ g = 0 ∧
        (∀ r, (route h a).leg.output σ *ᵥ u ≠ Junction.gauge (w σ) *ᵥ r) ∧
        (∀ r, (route j b).leg.output σ *ᵥ v ≠ Junction.gauge (w σ) *ᵥ r) ∧
        ∀ δ ∈ Ioc (0:ℝ) 1, ∀ F : Geometry.Vector δ,
          ¬ F.realizes (w σ) (fun t =>
            (he σ hσ).transport.eval t ((route h a).leg.output σ *ᵥ u)) :=
  Geometry.matched_no_vector _ _ hc he

#print axioms column_cont
#print axioms horizon_solution
#print axioms infinity_solution
#print axioms kerr_crossing
end PC3461.Evans
