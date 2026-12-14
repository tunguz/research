import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Order three. From a holomorphic chart and its degree-36 polynomial
with the indicated bounds, prove exclusion of the entire outer annulus
at every angular value above the cutoff in THREE_ENLARGED.md. -/

open Metric Set Asymptotics
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Three

def outer : ℝ := 56/1000
def captured : ℝ := 49/1000
def inner : ℝ := 22/1000
def shift : ℝ := 1/10000
def scale : ℝ := 5/59
def seed : ℝ :=
  let m := (1-scale)/3
  8*m^3*(1-m)^2*(1-2*m)
def cutoff : ℝ := seed * Real.exp (-shift*scale^2)
def logValue (K : ℝ) := Real.log (K/seed)/scale^2

theorem seed_pos : 0 < seed := by norm_num [seed,scale]

theorem cutoff_lt : 0 < cutoff ∧ cutoff < seed := by
  unfold cutoff
  have h := seed_pos
  refine ⟨by positivity, mul_lt_of_lt_one_right h ?_⟩
  exact Real.exp_lt_one_iff.mpr (by norm_num [shift,scale])

theorem logValue_strict : StrictMonoOn logValue (Ioi 0) := by
  intro a ha b hb hab
  exact div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos ha seed_pos) (div_lt_div_of_pos_right hab seed_pos))
    (by norm_num [scale])

theorem log_cutoff : logValue cutoff = -shift := by
  have h := seed_pos
  unfold cutoff logValue
  rw [mul_div_cancel_left₀ _ h.ne',Real.log_exp,mul_div_cancel_right₀ _ (by norm_num [scale])]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Γ P : E → ℂ} {x : E} {ρ s Z K : ℝ}

structure Chart (Γ P : E → ℂ) : Prop where
  analytic : DifferentiableOn ℂ Γ (ball 0 outer)
  polynomial : DifferentiableOn ℂ P (ball 0 outer)
  origin : Γ 0 = P 0
  taylor : (fun z => Γ z - P z) =o[𝓝 0] (fun z => ‖z‖^36)
  size : ∀ z ∈ ball 0 outer, ‖Γ z‖ ≤ 120*outer^2
  price : ∀ z ∈ ball 0 outer, ‖P z‖ ≤ 49/100 - 120*outer^2

theorem schwarz (h : Chart Γ P) (hx : ‖x‖ ≤ captured) :
    ‖Γ x - P x‖ ≤ 49/100 * (‖x‖/outer)^37 := by
  let f := fun z => Γ z - P z
  have hd : DifferentiableOn ℂ f (ball 0 outer) := h.analytic.sub h.polynomial
  have hf : f 0 = 0 := by simp [f,h.origin]
  have hm : MapsTo f (ball 0 outer) (closedBall (f 0) (49/100)) := by
    intro z hz
    rw [mem_closedBall,hf,dist_zero_right]
    refine (norm_sub_le (Γ z) (P z)).trans ?_
    linarith only [h.size z hz,h.price z hz]
  have ht : (fun z => f z - f 0) =o[𝓝 0] (fun z => ‖z - 0‖^36) := by
    simp only [hf,sub_zero]
    exact h.taylor
  have hb : x ∈ ball 0 outer := by
    rw [mem_ball,dist_zero_right]
    exact hx.trans_lt (by norm_num [captured,outer])
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm ht hb
  rw [hf,dist_zero_right,dist_zero_right] at he
  exact he

/-- Divide the angular barrier by ρ² before bounding it at the two endpoints. -/
def barrier (r : ℝ) : ℝ :=
  ((304/1000)^2/48+shift) * r^(-2:ℤ) + 2*r + ((49/100)/outer^37) * r^35

theorem barrier_convex : ConvexOn ℝ (Ioi 0) barrier := by
  have h₀ : ConvexOn ℝ (Ioi 0) fun r : ℝ => ((304/1000)^2/48+shift) * r^(-2:ℤ) :=
    ConvexOn.smul (by norm_num [shift]) (convexOn_zpow (-2))
  have h₁ : ConvexOn ℝ (Ioi 0) fun r : ℝ => 2*r :=
    ConvexOn.smul (by norm_num : (0:ℝ) ≤ 2) (convexOn_id (convex_Ioi 0))
  have h₂ : ConvexOn ℝ (Ioi 0) fun r : ℝ => ((49/100)/outer^37) * r^35 :=
    ConvexOn.smul (by unfold outer; positivity)
      ((convexOn_pow 35).subset Ioi_subset_Ici_self (convex_Ioi _))
  exact (h₀.add h₁).add h₂

theorem annulus (hl : inner ≤ ρ) (hu : ρ ≤ captured) :
    (304/1000)^2/48 - (426/100)*ρ^2 + 2*ρ^3 + 49/100 * (ρ/outer)^37 < -shift := by
  have hp : 0 < ρ := lt_of_lt_of_le (by norm_num [inner]) hl
  have hs : ρ ∈ segment ℝ inner captured := by
    rw [segment_eq_Icc (by norm_num [inner,captured])]
    exact ⟨hl,hu⟩
  have hi := barrier_convex.le_on_segment
    (by norm_num [inner] : inner ∈ Ioi (0:ℝ))
    (by norm_num [captured] : captured ∈ Ioi (0:ℝ)) hs
  have hb : barrier ρ < 426/100 := hi.trans_lt (by
    rw [max_lt_iff]; norm_num [barrier,outer,shift,inner,captured])
  have hq := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hp)
  unfold barrier at hq
  rw [show (-2:ℤ) = -((2:ℕ):ℤ) by rfl, zpow_neg, zpow_natCast,
      add_mul,add_mul,mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hp.ne'),mul_one] at hq
  rw [div_pow ρ outer 37]
  rw [div_eq_mul_inv _ (outer^37)] at hq ⊢
  linarith only [hq]

/-- Real evaluation of the parameter and the bounds on the linear,
quadratic, and remaining terms of the polynomial. -/
def Slice (Γ P : E → ℂ) (x : E) (K : ℝ) : Prop :=
  ‖x‖ ≤ captured ∧ (Γ x).re = logValue K ∧
    ∃ s Z : ℝ, ‖x‖^2 = s^2+Z^2 ∧
    (P x).re ≤ (304/1000)*|Z| - (1634/100)*Z^2 - (426/100)*s^2 + 2*‖x‖^3

theorem chartCapture (h : Chart Γ P) (hk : cutoff ≤ K) (hs : Slice Γ P x K) :
    ‖x‖ < inner := by
  obtain ⟨hr,hg,s,Z,hd,hp⟩ := hs
  have hlog := logValue_strict.monotoneOn
    (show cutoff ∈ Ioi (0:ℝ) from cutoff_lt.1)
    (show K ∈ Ioi (0:ℝ) from cutoff_lt.1.trans_le hk) hk
  rw [log_cutoff,← hg] at hlog
  by_contra! hl
  have he := (Complex.re_le_norm (Γ x-P x)).trans (schwarz h hr)
  rw [Complex.sub_re] at he
  have hq : (304/1000)*|Z| - 12*Z^2 ≤ (304/1000)^2/48 := by
    rw [← sq_abs Z]
    linarith only [sq_nonneg (24*|Z|-304/1000)]
  linarith only [hlog,annulus hl hr,he,hd,hp,hq,sq_nonneg Z]

#print axioms seed_pos
#print axioms cutoff_lt
#print axioms logValue_strict
#print axioms log_cutoff
#print axioms schwarz
#print axioms barrier_convex
#print axioms annulus
#print axioms chartCapture
end PC3461.Projection.Three
end
