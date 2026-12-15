import EvansChain
import EvansScaleContinuity
import EvansScaleBound
import EvansInfinityCollar

/-! Two finite-degree singular ends in the coordinates of the interval run.
The input is a differentiable trial, coefficient arrays and the exact residual
identity. No exact starting value or initial error is assumed. -/
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace PC3461.Evans
open Volterra Horizon

inductive Side where
  | inner
  | outer

def radius : ℝ := 8 / 10^6
theorem radius_pos : 0 < radius := by norm_num [radius]

def index : Side → ℕ
  | .inner => 129
  | .outer => 115

def speed : Side → J → ℝ
  | .inner => fun t => radius * t.val^2
  | .outer => Subtype.val

def generator : Side → Rate → Horizon.Jet →ₗ[ℝ] Horizon.Jet
  | .inner => fun s => scaledK (k s.val)
  | .outer => fun _ => -Infinity.M₀

def budget : Side → ℝ
  | .inner => 68 / 10^6
  | .outer => 103 / 10

def residualCap : Side → ℝ
  | .inner => 74 / 10^55
  | .outer => 58 / 10^55

def errorCap : Side → ℝ
  | .inner => 11 / 10^50
  | .outer => 17 / 10^56

def threshold : Side → ℝ
  | .inner => ((129:ℝ) + 1) * radius / scaledEnvelope
  | .outer => (115:ℝ) + 1

theorem k_pos (s : Rate) : 0 < k s.val := by
  have hs := bracket.1.trans_le s.property.1
  unfold k w
  positivity

theorem threshold_lower : (140:ℝ) / 10^6 ≤ threshold .inner := by
  rw [threshold, le_div_iff₀ scaledEnvelope_pos]
  unfold radius
  linarith [scaledEnvelope_le]

theorem margin (b : Side) : 0 < threshold b ∧ budget b ≤ threshold b / 2 := by
  cases b with
  | inner => unfold budget; constructor <;> linarith [threshold_lower]
  | outer => norm_num [threshold, budget]

theorem collar_error (b : Side) {η ρ : ℝ} (hη : η ≤ budget b) (hρ : ρ ≤ residualCap b) :
    ρ / (threshold b - η) ≤ errorCap b := by
  obtain ⟨h,h'⟩ := margin b
  rw [div_le_iff₀ (show 0 < threshold b - η by linarith)]
  cases b with
  | inner =>
    simp only [budget, residualCap, errorCap] at hη hρ ⊢
    linarith [threshold_lower]
  | outer =>
    simp only [budget, residualCap, errorCap, threshold] at hη hρ ⊢
    linarith

/-- One column, scaled to 0<t≤1. C and R have already been divided by
the required powers of t. The factor f stays outside both arrays. -/
structure Trial (b : Side) (s : Rate) where
  m : ℕ
  l : ℕ
  f : J → ℝ
  hf : Continuous f
  hf1 : ∀ t, 1 ≤ f t
  C : Fin m → Horizon.Jet →L[ℝ] Horizon.Jet
  R : Fin l → Horizon.Jet
  T : ℝ → Horizon.Jet
  hT : Differentiable ℝ T
  hR : Residual (generator b s) (speed b) (index b) f C R T
  hC : mass C ≤ budget b

variable {b : Side} {s : Rate}

def Trial.input : {b : Side} → Trial b s → Input Horizon.Jet
  | .inner, p => scaledData (k_pos s).le 129 p.hf p.hf1 p.C p.R
  | .outer, p => Infinity.collarData 115 p.hf p.hf1 p.C p.R

def Trial.problem : {b : Side} → Trial b s → Data Horizon.Jet
  | .inner, p => p.input.horizon radius_pos
  | .outer, p => p.input.infinity

theorem Trial.limit_eq (p : Trial b s) : p.problem.threshold = threshold b := by
  cases b <;> simp [problem, input, Input.horizon, Input.infinity, Data.threshold,
    scaledData, Infinity.collarData, threshold]

theorem Trial.small (p : Trial b s) : p.problem.η < p.problem.threshold := by
  rw [p.limit_eq]
  have e : p.problem.η = mass p.C := by cases b <;> rfl
  rw [e]
  have h := p.hC
  obtain ⟨a,c⟩ := margin b
  linarith

def Trial.endValue (p : Trial b s) : Horizon.Jet :=
  p.T 1 + p.problem.solution p.small ⟨1, zero_lt_one, le_rfl⟩

def Trial.width (p : Trial b s) := mass p.R / (threshold b - mass p.C)

theorem Trial.bound (p : Trial b s) : ‖p.endValue - p.T 1‖ ≤ p.width := by
  rw [endValue, add_sub_cancel_left]
  refine ((p.problem.solution p.small).norm_coe_le_norm _).trans ?_
  have h := p.problem.fixed_bound p.small (p.problem.solution_eq p.small)
  rw [p.limit_eq] at h
  cases b <;> exact h

theorem Trial.cap (p : Trial b s) (hr : mass p.R ≤ residualCap b) :
    p.width ≤ errorCap b := collar_error b p.hC hr

theorem Trial.end_eq (p : Trial b s) {w : Space Horizon.Jet}
    (hw : ∀ t, w t = p.problem.integral w t) :
    p.endValue = p.T 1 + w ⟨1,zero_lt_one,le_rfl⟩ := by
  have he := (p.problem.contract p.small).fixedPoint_unique'
    (p.problem.solution_eq p.small) (y := w)
    (BoundedContinuousFunction.ext (fun t => (hw t).symm))
  rw [endValue, he]

/-- The same terminal vector used in the transfer comes from an actual
solution through the full singular collar with the prescribed leading limit. -/
theorem Trial.solution (p : Trial b s) :
    ∃ Y : ℝ → Horizon.Jet, Y 1 = p.endValue ∧
      Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (p.T 0)) ∧
      Continuous (fun t : J => Y t.val) ∧
      (∀ t : J, ‖Y t.val - p.T t.val‖ ≤ t.val^(index b+1) * p.width) ∧
      (∀ t : J, t.val < 1 → HasDerivAt Y
        ((1/speed b t) • rhs (generator b s) p.f p.C t (Y t.val)) t.val) := by
  have h : mass p.C < threshold b := by
    obtain ⟨u,v⟩ := margin b
    linarith [p.hC]
  cases b with
  | inner =>
    obtain ⟨w,hw,Y,hY,hrest⟩ := scaled_collar (k_pos s).le 129 radius_pos
      p.hf p.hf1 p.C p.R (by simpa [threshold] using h) p.hT p.hR
    refine ⟨Y, hY.trans (p.end_eq hw).symm, ?_⟩
    simpa only [width, threshold, index, speed, generator, Nat.cast_ofNat] using hrest
  | outer =>
    obtain ⟨w,hw,Y,hY,hrest⟩ := Infinity.collar 115
      p.hf p.hf1 p.C p.R (by simpa [threshold] using h) p.hT p.hR
    refine ⟨Y, hY.trans (p.end_eq hw).symm, ?_⟩
    simpa only [width, threshold, index, speed, generator, Nat.cast_ofNat] using hrest

#print axioms k_pos
#print axioms threshold_lower
#print axioms margin
#print axioms collar_error
#print axioms Trial.bound
#print axioms Trial.cap
#print axioms Trial.solution
end PC3461.Evans
