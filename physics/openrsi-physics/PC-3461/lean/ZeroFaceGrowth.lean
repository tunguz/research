import ZeroConeCap
import ZeroFaceForward

/- Energy growth and its incompatibility with a fixed endpoint
slope at a regular return on the same limiting face. -/
open Filter Topology
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Face

variable {x y z s r ξ G A b U V : ℝ → ℝ} {B : Band} {M : Form} {w₀ w X Y Z S R T : ℝ}

set_option maxHeartbeats 2000000 in
theorem energy_deriv (M : Form) (hx : HasDerivAt x X w) (hy : HasDerivAt y Y w)
    (hz : HasDerivAt z Z w) (hs : HasDerivAt s S w) (hr : HasDerivAt r R w)
    (ht : HasDerivAt ξ T w) :
    HasDerivAt (fun a => energy M (x a) (y a) (z a) (s a) (r a) (ξ a))
      (2 * bilinear M (x w) (y w) (z w) (s w) (r w) (ξ w) X Y Z S R T) w := by
  have d₁ := ((((hx.const_mul (M.c11:ℝ)).fun_add (hy.const_mul (M.c12:ℝ))).fun_add
    (hz.const_mul (M.c13:ℝ))).fun_add (hs.const_mul (M.c14:ℝ))).fun_add (hr.const_mul (M.c15:ℝ))
  have d₂ := ((((hx.const_mul (M.c12:ℝ)).fun_add (hy.const_mul (M.c22:ℝ))).fun_add
    (hz.const_mul (M.c23:ℝ))).fun_add (hs.const_mul (M.c24:ℝ))).fun_add (hr.const_mul (M.c25:ℝ))
  have d₃ := ((((hx.const_mul (M.c13:ℝ)).fun_add (hy.const_mul (M.c23:ℝ))).fun_add
    (hz.const_mul (M.c33:ℝ))).fun_add (hs.const_mul (M.c34:ℝ))).fun_add (hr.const_mul (M.c35:ℝ))
  have d₄ := ((((hx.const_mul (M.c14:ℝ)).fun_add (hy.const_mul (M.c24:ℝ))).fun_add
    (hz.const_mul (M.c34:ℝ))).fun_add (hs.const_mul (M.c44:ℝ))).fun_add (hr.const_mul (M.c45:ℝ))
  have d₅ := ((((hx.const_mul (M.c15:ℝ)).fun_add (hy.const_mul (M.c25:ℝ))).fun_add
    (hz.const_mul (M.c35:ℝ))).fun_add (hs.const_mul (M.c45:ℝ))).fun_add (hr.const_mul (M.c55:ℝ))
  have d₆ := ht.const_mul (M.c66:ℝ)
  refine ((((((d₁.fun_mul hx).fun_add (d₂.fun_mul hy)).fun_add (d₃.fun_mul hz)).fun_add
    (d₄.fun_mul hs)).fun_add (d₅.fun_mul hr)).fun_add (d₆.fun_mul ht)).congr_deriv ?_
  unfold bilinear c1 c2 c3 c4 c5
  ring

/-- The first five equations are reused verbatim. The last row is the
variation of X' = 1/b + X/2 in the coordinate w = −log Q. -/
structure Linear (G A b U V x y z s r ξ : ℝ → ℝ) (w₀ : ℝ) : Prop
    extends Cone.Linear G A b U V x y z s r w₀ where
  dξ : ∀ w ≥ w₀, HasDerivAt ξ (row₆ (1/b w) (z w) (ξ w)) w

def value (M : Form) (x y z s r ξ : ℝ → ℝ) (w : ℝ) :=
  energy M (x w) (y w) (z w) (s w) (r w) (ξ w)

theorem Linear.growth (l : Linear G A b U V x y z s r ξ w₀)
    (h : Return B G A b U V w₀) (hw : w₀ ≤ w) :
    ∃ p, HasDerivAt (value B.matrix x y z s r ξ) p w ∧
        14/25 * value B.matrix x y z s r ξ w ≤ p := by
  refine ⟨rate B.matrix (1/b w) (G w) (A w) (U w) (V w) (x w) (y w) (z w) (s w) (r w) (ξ w),
    energy_deriv B.matrix (l.dx w hw) (l.dy w hw) (l.dz w hw) (l.ds w hw)
      (l.dr w hw) (l.dξ w hw), ?_⟩
  by_cases nz : Nonzero (x w) (y w) (z w) (s w) (r w) (ξ w)
  · exact ((h.box hw).positive _ _ _ _ _ _ nz).le
  · unfold Nonzero at nz
    obtain ⟨a,b,c,d,e,f⟩ := not_not.mp nz
    simp [value, energy, rate, bilinear, c1, c2, c3, c4, c5, a,b,c,d,e,f]

theorem Linear.exponential_bound (l : Linear G A b U V x y z s r ξ w₀)
    (h : Return B G A b U V w₀) (hw : w₀ ≤ w) :
    Real.exp (14/25 * (w-w₀)) * value B.matrix x y z s r ξ w₀ ≤
      value B.matrix x y z s r ξ w :=
  Cone.exponential (fun _ a => l.growth h a) hw

/-- At fixed right slope the position of the right endpoint is fixed
on each of the two faces. The last variation therefore tends to zero. -/
structure FixedCap (x y z s r ξ : ℝ → ℝ) : Prop extends Cone.Cap x y z s r 0 where
  position : Tendsto ξ atTop (𝓝 0)

theorem FixedCap.limit (c : FixedCap x y z s r ξ) (B : Band) :
    ∃ L, Tendsto (value B.matrix x y z s r ξ) atTop (𝓝 L) ∧ L ≤ 0 := by
  obtain ⟨L,hx⟩ := c.gx
  have hz : Tendsto z atTop (𝓝 0) := by simpa using c.bz
  refine ⟨energy B.matrix L 0 0 0 0 0, ?_, ?_⟩
  · let E := fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      energy B.matrix p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
    have he : Continuous E := by
      unfold E energy bilinear c1 c2 c3 c4 c5
      fun_prop
    change Tendsto (E ∘ fun a => (x a, y a, z a, s a, r a, ξ a)) atTop (𝓝 (E (L,0,0,0,0,0)))
    exact (he.tendsto (L,0,0,0,0,0)).comp
      (hx.prodMk_nhds (c.ay.prodMk_nhds (hz.prodMk_nhds (c.us.prodMk_nhds
        (c.vr.prodMk_nhds c.position)))))
  · cases B <;> norm_num [energy,bilinear,c1,Band.matrix,C,E] <;> nlinarith only [sq_nonneg L]

theorem cap_obstruction (h : Return B G A b U V w₀)
    (l : Linear G A b U V x y z s r ξ w₀) (c : FixedCap x y z s r ξ) :
    value B.matrix x y z s r ξ w₀ ≤ 0 := by
  by_contra! hp
  obtain ⟨L,hL,hle⟩ := c.limit B
  obtain ⟨w,hw,hw'⟩ := ((eventually_ge_atTop w₀).and
    (hL.eventually_lt_const (hle.trans_lt hp))).exists
  have e : 1 ≤ Real.exp (14/25 * (w-w₀)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hw))
  exact (not_lt_of_ge ((le_mul_of_one_le_left hp.le e).trans
    (l.exponential_bound h hw))) hw'

#print axioms energy_deriv
#print axioms Linear.growth
#print axioms Linear.exponential_bound
#print axioms FixedCap.limit
#print axioms cap_obstruction
end PC3461.Projection.Zero.Face
