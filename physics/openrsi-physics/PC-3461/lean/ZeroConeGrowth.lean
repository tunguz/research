import ZeroConeMatrix
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/- Growth in the equal-Q coordinate of zero_slope_cone.md, §§3–4.
The time variable w denotes −log Q, and t = 1/b. -/
open Set
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Cone

variable {x y z s r : ℝ → ℝ} {w X Y Z S R : ℝ}

set_option maxHeartbeats 1000000 in
theorem energy_deriv (hx : HasDerivAt x X w) (hy : HasDerivAt y Y w)
    (hz : HasDerivAt z Z w) (hs : HasDerivAt s S w) (hr : HasDerivAt r R w) :
    HasDerivAt (fun a => energy (x a) (y a) (z a) (s a) (r a))
      (2 * bilinear (x w) (y w) (z w) (s w) (r w) X Y Z S R) w := by
  have d₁ := ((((hx.const_mul (-2011)).fun_sub (hy.const_mul 1205)).fun_sub
    (hz.const_mul 2011)).fun_sub (hs.const_mul 498)).fun_add (hr.const_mul 1408)
  have d₂ := ((((hx.const_mul (-1205)).fun_sub (hy.const_mul 2011)).fun_sub
    (hz.const_mul 670)).fun_sub (hs.const_mul 1458)).fun_add (hr.const_mul 1156)
  have d₃ := ((((hx.const_mul (-2011)).fun_sub (hy.const_mul 670)).fun_add
    (hz.const_mul 1124)).fun_sub (hs.const_mul 1086)).fun_add (hr.const_mul 217)
  have d₄ := ((((hx.const_mul (-498)).fun_sub (hy.const_mul 1458)).fun_sub
    (hz.const_mul 1086)).fun_sub (hs.const_mul 2011)).fun_sub (hr.const_mul 2011)
  have d₅ := ((((hx.const_mul 1408).fun_add (hy.const_mul 1156)).fun_add
    (hz.const_mul 217)).fun_sub (hs.const_mul 2011)).fun_add (hr.const_mul 1237)
  refine (((((d₁.fun_mul hx).fun_add (d₂.fun_mul hy)).fun_add (d₃.fun_mul hz)).fun_add
    (d₄.fun_mul hs)).fun_add (d₅.fun_mul hr)).congr_deriv ?_
  unfold bilinear c₁ c₂ c₃ c₄ c₅
  ring

/-- Conditions at a single point on a trajectory in the forward box. -/
structure Variation (x y z s r : ℝ → ℝ) (w t G A U V : ℝ) : Prop where
  ht : 0 ≤ t ∧ t ≤ 5/13
  hg : 3/5 ≤ G ∧ G ≤ 1
  ha : 0 ≤ A ∧ A ≤ 6/25
  hu : 0 ≤ U ∧ U ≤ 3/25
  hv : 0 ≤ V ∧ V ≤ 9/25
  dx : HasDerivAt x (row₁ t A (y w) (z w)) w
  dy : HasDerivAt y (row₂ t U (y w) (z w) (s w)) w
  dz : HasDerivAt z (row₃ t G (x w) (z w)) w
  ds : HasDerivAt s (row₄ t G V (x w) (z w) (s w) (r w)) w
  dr : HasDerivAt r (row₅ t U (z w) (s w) (r w)) w

def value (x y z s r : ℝ → ℝ) (w : ℝ) := energy (x w) (y w) (z w) (s w) (r w)

theorem Variation.growth {t G A U V : ℝ} (h : Variation x y z s r w t G A U V) :
    ∃ p, HasDerivAt (value x y z s r) p w ∧ 14/25 * value x y z s r w ≤ p := by
  refine ⟨rate t G A U V (x w) (y w) (z w) (s w) (r w),
    energy_deriv h.dx h.dy h.dz h.ds h.dr, ?_⟩
  by_cases nz : Nonzero (x w) (y w) (z w) (s w) (r w)
  · exact (positive h.ht h.hg h.ha h.hu h.hv _ _ _ _ _ nz).le
  · unfold Nonzero at nz
    obtain ⟨a,b,c,d,e⟩ := not_not.mp nz
    simp [value, energy, rate, bilinear, c₁, c₂, c₃, c₄, c₅, a,b,c,d,e]

theorem exponential {f : ℝ → ℝ} {w₀ : ℝ}
    (bound : ∀ a ≥ w₀, ∃ p, HasDerivAt f p a ∧ 14/25 * f a ≤ p)
    (hw : w₀ ≤ w) : Real.exp (14/25 * (w-w₀)) * f w₀ ≤ f w := by
  let g := fun a => Real.exp (-(14/25 * (a-w₀))) * f a
  have hg (a : ℝ) (ha : w₀ ≤ a) : ∃ d, HasDerivAt g d a ∧ 0 ≤ d := by
    obtain ⟨p,hp,hp'⟩ := bound a ha
    have d := (((hasDerivAt_id' a).sub_const w₀).const_mul (-(14/25))).exp.fun_mul hp
    simp only [neg_mul] at d
    refine ⟨_, d, ?_⟩
    convert mul_nonneg (Real.exp_pos (-(14/25 * (a-w₀)))).le (sub_nonneg.mpr hp') using 1
    ring
  have mon : MonotoneOn g (Ici w₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici w₀) ?_ ?_ ?_
    · intro a ha
      obtain ⟨_, h, _⟩ := hg a ha
      exact h.continuousAt.continuousWithinAt
    · intro a ha
      obtain ⟨_, h, _⟩ := hg a (interior_subset ha)
      exact h.differentiableAt.differentiableWithinAt
    · intro a ha
      obtain ⟨_,h,h'⟩ := hg a (interior_subset ha)
      rwa [h.deriv]
  have H := mon (show w₀ ∈ Ici w₀ from mem_Ici.mpr le_rfl) (show w ∈ Ici w₀ from hw) hw
  change Real.exp (-(14/25 * (w₀-w₀))) * f w₀ ≤ Real.exp (-(14/25 * (w-w₀))) * f w at H
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg] at H
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mp H

def OnRay (x y z s r : ℝ → ℝ) (w₀ : ℝ) :=
  ∀ w ≥ w₀, ∃ t G A U V, Variation x y z s r w t G A U V

variable {w₀ : ℝ}

theorem OnRay.exponential_bound (h : OnRay x y z s r w₀) (hw : w₀ ≤ w) :
    Real.exp (14/25 * (w-w₀)) * value x y z s r w₀ ≤ value x y z s r w := by
  refine exponential ?_ hw
  intro a ha
  obtain ⟨_,_,_,_,_,v⟩ := h a ha
  exact v.growth

theorem OnRay.unbounded (h : OnRay x y z s r w₀) (init : 0 < value x y z s r w₀)
    (B : ℝ) : ∃ w ≥ w₀, B < value x y z s r w := by
  let L := |B| / value x y z s r w₀
  have hL : 0 ≤ L := div_nonneg (abs_nonneg _) init.le
  have eq : 14/25 * (w₀ + 25/14 * L - w₀) = L := by ring
  have hw : w₀ ≤ w₀ + 25/14 * L := by linarith
  refine ⟨_, hw, lt_of_lt_of_le ?_ (h.exponential_bound hw)⟩
  rw [eq]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp L) init.le)
  rw [add_mul, one_mul, show L * value x y z s r w₀ = |B| from div_mul_cancel₀ _ init.ne']
  exact lt_add_of_le_of_pos (le_abs_self _) init

#print axioms energy_deriv
#print axioms Variation.growth
#print axioms OnRay.exponential_bound
#print axioms OnRay.unbounded
end PC3461.Projection.Zero.Cone
