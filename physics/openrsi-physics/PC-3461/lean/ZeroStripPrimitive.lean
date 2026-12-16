import ZeroStripGrowth

/- The first two primitives of exp(30(T₀−t)) in decreasing t.
We estimate the slope error in differential form. -/
open Set Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Strip
open Direct (C H rx)

def hmin (τ : ℝ) := 1 - 8*τ
def coeff (τ : ℝ) := 8/hmin τ + 54*τ/(hmin τ)^2
def first (τ t : ℝ) := (amp τ t - 1)/30
def second (τ t : ℝ) := (amp τ t - 1 - 30*(τ-t))/900

variable {w₀ w : ℝ} {f g : ℝ → ℝ}

/-- Comparison with a differentiable symmetric upper bound. -/
theorem envelope (zero : f w₀ = 0) (start : g w₀ = 0)
    (slope : ∀ v ≥ w₀, ∃ p q, HasDerivAt f p v ∧ HasDerivAt g q v ∧ |p| ≤ q)
    (hw : w₀ ≤ w) : |f w| ≤ g w := by
  have both (c : ℝ) (hc : |c| = 1) : c*f w ≤ g w := by
    have pair (v : ℝ) (hv : w₀ ≤ v) :
        ∃ d, HasDerivAt (fun x => g x - c*f x) d v ∧ 0 ≤ d := by
      obtain ⟨p,q,hp,hq,cmp⟩ := slope v hv
      refine ⟨_,hq.fun_sub (hp.const_mul c),sub_nonneg.mpr ((le_abs_self _).trans ?_)⟩
      rwa [abs_mul,hc,one_mul]
    have inc : g w₀-c*f w₀ ≤ g w-c*f w := by
      refine increase (f := fun x => g x - c*f x) hw ?_ (fun _ ha => pair _ ha.1.le)
      intro x hx
      obtain ⟨_,d,_⟩ := pair x hx
      exact d.continuousAt.continuousWithinAt
    rw [zero,start] at inc
    linarith only [inc]
  exact abs_le.mpr ⟨by linarith only [both (-1) (by norm_num)],
    by linarith only [both 1 (by norm_num)]⟩

namespace Segment
variable {T G a d h X Y Z W : ℝ → ℝ} {τ : ℝ}
variable (b : Segment T G a d h X Y Z W w₀)
include b

theorem h_bounds (hw : w₀ ≤ w) :
    hmin (T w) ≤ H (T w) (G w) ∧ H (T w) (G w) ≤ 1+4*T w := by
  have t := b.tg w hw
  have g := b.warp w hw
  unfold hmin H C
  constructor <;> nlinarith only [mul_pos t g.1,mul_lt_mul_of_pos_left g.2 t]

theorem least_H (cap : T w₀ ≤ τ) (hw : w₀ ≤ w) : hmin τ ≤ H (T w) (G w) := by
  apply le_trans _ (b.h_bounds hw).1
  unfold hmin
  linarith only [cap,b.small hw]

omit b in
theorem hpos (short : τ ≤ 1/25) : 0 < hmin τ := by
  unfold hmin
  linarith only [short]

theorem first_deriv (hw : w₀ ≤ w) :
    HasDerivAt (fun v => first (T w₀) (T v)) (T w * amp (T w₀) (T w)) w := by
  refine (((b.amp_deriv hw).sub_const 1).div_const 30).congr_deriv ?_
  ring

theorem second_deriv (hw : w₀ ≤ w) :
    HasDerivAt (fun v => second (T w₀) (T v)) (T w * first (T w₀) (T w)) w := by
  refine ((((b.amp_deriv hw).sub_const 1).fun_sub
    (((b.dt w hw).const_sub (T w₀)).const_mul 30)).div_const 900).congr_deriv ?_
  unfold first
  ring

theorem warp_rate (cap : T w₀ ≤ τ) (short : τ ≤ 1/25) (hw : w₀ ≤ w) :
    |rx (T w) (G w) (a w) (X w) (Y w)| ≤
      T w*coeff τ*(size (X w₀) (Y w₀) (Z w₀)*amp (T w₀) (T w)) := by
  let M := size (X w₀) (Y w₀) (Z w₀)*amp (T w₀) (T w)
  have hg : size (X w) (Y w) (Z w) ≤ M := b.growth hw
  obtain ⟨hx,hz⟩ := max_le_iff.mp hg
  have hy : |Y w| ≤ 8*M := by linarith only [(max_le_iff.mp hz).1]
  have ht := b.tg w hw
  have tt := (b.small hw).trans cap
  have hl := hpos short
  have hh := b.least_H cap hw
  have hp := hl.trans_le hh
  have hm := (abs_nonneg _).trans hx
  have step : |12*T w/H (T w) (G w)| ≤ 12*τ/hmin τ := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by linarith only [tt,ht]) (by linarith only [tt,ht]) hl hh
  have step' : |12*T w/H (T w) (G w)*a w| ≤ 12*τ/hmin τ*(9/2) := by
    rw [abs_mul]
    exact mul_le_mul step (b.slope hw) (abs_nonneg _) ((abs_nonneg _).trans step)
  have sum := (abs_add_le (Y w) _).trans
    (add_le_add hy ((abs_mul _ (X w)).le.trans
      (mul_le_mul step' hx (abs_nonneg _) ((abs_nonneg _).trans step'))))
  unfold rx
  rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg ht.le hp.le)]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_left ht.le hl hh) sum
    (abs_nonneg _) (div_nonneg ht.le hl.le))
  change _ ≤ T w*coeff τ*M
  unfold coeff
  exact le_of_eq (by ring)

theorem warp_change (cap : T w₀ ≤ τ) (short : τ ≤ 1/25) (hw : w₀ ≤ w) :
    |X w - X w₀| ≤
      coeff τ * size (X w₀) (Y w₀) (Z w₀) * first (T w₀) (T w) := by
  refine envelope (f := fun v => X v-X w₀)
    (g := fun v => coeff τ * size (X w₀) (Y w₀) (Z w₀) * first (T w₀) (T v))
    (by simp) (by simp [first,amp]) ?_ hw
  intro v hv
  refine ⟨_,_,(b.dx v hv).sub_const (X w₀), (b.first_deriv hv).const_mul _, ?_⟩
  convert b.warp_rate cap short hv using 1
  ring

end Segment

#print axioms envelope
#print axioms Segment.warp_rate
#print axioms Segment.warp_change
end PC3461.Projection.Zero.Strip
