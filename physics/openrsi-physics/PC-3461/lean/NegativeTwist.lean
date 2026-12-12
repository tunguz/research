import PositiveReduction
import PositiveTwist

/- The second column of the angular flux has diagonal component
   G(P Z' - Y Y'). At zero twist its endpoint values have incompatible
   signs when Λ < 0. All endpoint derivatives below are one-sided. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace PC3461.NegativeTwist
open PositiveReduction PositiveTwist

variable {a b Λ x k : ℝ} {d : OrbitData}
local notation "J" => Ioo a b
local notation "I" => Icc a b

private theorem entryZ (r : RegularSphericalData a b d)
    (v : VacuumEquations Λ a b d) (hx : x ∈ J) :
    deriv (deriv d.g22) x = -(deriv d.gamma x / d.gamma x)*deriv d.g22 x -
      (F d x / d.gamma x^2)*d.g22 x + 1/d.gamma x^2 := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have hd := (r.angular_positive x hx).2.ne'
  have sandwich : d.determinant x *
      (d.gramDerivative x * d.gramInverse x * d.gramDerivative x) 1 1 =
      deriv d.determinant x * deriv d.g22 x - E d x * d.g22 x := by
    rw [det1 r hx]
    simp [Matrix.mul_apply, Fin.sum_univ_two, OrbitData.gramDerivative,
      OrbitData.gramInverse, OrbitData.gram, E]
    field_simp
    ring
  have h := v.angular x hx 1 1
  unfold OrbitData.ricciAngular OrbitData.hAngular OrbitData.hRadial at h
  have hder : HasDerivAt (fun y => d.gramDerivative y 1 1)
      (deriv (deriv d.g22) x) x := dif2 r.smooth_g22 hx
  rw [((dif (smoothD r) hx).fun_mul hder).deriv, div_mul_eq_mul_div, sandwich,
      energy r v hx] at h
  simp [OrbitData.gramDerivative, OrbitData.gram] at h
  apply mul_left_cancel₀ hd
  unfold OrbitData.determinant at h ⊢
  linear_combination (norm := (field_simp; ring)) -2 * h

/-- Angular current with one-sided values at the axes. -/
def current (d : OrbitData) (a b x : ℝ) : ℝ :=
  d.gamma x * (d.g11 x * derivWithin d.g22 (Icc a b) x - d.g12 x * derivWithin d.g12 (Icc a b) x)

private theorem cder {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f I)
    (hab : a < b) : ContinuousOn (derivWithin f I) I :=
  ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp h).2.continuousOn

theorem current_deriv (r : RegularSphericalData a b d) (v : VacuumEquations Λ a b d)
    (x : ℝ) (hx : x ∈ J) : HasDerivAt (current d a b) (-2*Λ*d.gamma x) x := by
  have hg := (r.gamma_positive x (Ioo_subset_Icc_self hx)).ne'
  have pz := (dif r.smooth_g11 hx).fun_mul (dif2 r.smooth_g22 hx)
  have yy := (dif r.smooth_g12 hx).fun_mul (dif2 r.smooth_g12 hx)
  have dj := (dif r.smooth_gamma hx).fun_mul (pz.fun_sub yy)
  refine (dj.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [entryZ r v hx, entryY r v x hx]
    have he := energy r v hx
    unfold E OrbitData.determinant at he
    linear_combination (norm := (field_simp; ring)) d.gamma x * he
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [current, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]

private theorem twist_extension (r : RegularSphericalData a b d)
    (hk : ∀ x ∈ J, twist d x = k) (hx : x ∈ I) :
    d.gamma x * (d.g11 x * derivWithin d.g12 I x - d.g12 x * derivWithin d.g11 I x) = k := by
  let t := fun y => d.gamma y * (d.g11 y * derivWithin d.g12 I y -
    d.g12 y * derivWithin d.g11 I y)
  have tc : ContinuousOn t I := r.smooth_gamma.continuousOn.mul
    ((r.smooth_g11.continuousOn.mul (cder r.smooth_g12 r.interval_nonempty)).sub
      (r.smooth_g12.continuousOn.mul (cder r.smooth_g11 r.interval_nonempty)))
  have te : EqOn t (fun _ => k) J := by
    intro y hy
    simp only [t, derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact hk y hy
  exact te.of_subset_closure tc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo r.interval_nonempty.ne]) hx

private theorem vanish {p y z : ℝ} (hp : p = 0) (hd : p*z-y^2 = 0) : y = 0 := by
  rw [hp, zero_mul, zero_sub, neg_eq_zero] at hd
  exact sq_eq_zero_iff.mp hd

private theorem axis_current (r : RegularSphericalData a b d)
    (hk : ∀ x ∈ J, twist d x = 0) (hx : x ∈ I) (hz : d.determinant x = 0) :
    current d a b x = 0 ∨
      current d a b x = d.gamma x * derivWithin d.determinant I x := by
  unfold OrbitData.determinant at hz
  rcases eq_or_ne (d.g11 x) 0 with hp|hp
  · left
    simp [current, hp, vanish hp hz]
  right
  have he := (mul_eq_zero.mp (twist_extension r hk hx)).resolve_left (r.gamma_positive x hx).ne'
  have hu := uniqueDiffOn_Icc r.interval_nonempty
  have p := (r.smooth_g11.differentiableOn (by simp) x hx).hasDerivWithinAt
  have y := (r.smooth_g12.differentiableOn (by simp) x hx).hasDerivWithinAt
  have z := (r.smooth_g22.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hdet : derivWithin d.determinant I x =
      derivWithin d.g11 I x * d.g22 x + d.g11 x * derivWithin d.g22 I x -
      2*d.g12 x * derivWithin d.g12 I x := by
    convert ((p.fun_mul z).sub (y.fun_pow 2)).derivWithin (hu x hx) using 1
    · rfl
    · norm_num
  rw [current, hdet]
  congr 1
  apply mul_left_cancel₀ hp
  linear_combination d.g12 x * he - derivWithin d.g11 I x * hz

theorem nonzero (hl : Λ < 0) (r : RegularSphericalData a b d)
    (v : VacuumEquations Λ a b d) (hk : ∀ x ∈ J, twist d x = k) :
    k ≠ 0 ∧ ∀ x ∈ I, 0 < d.g11 x := by
  have hab := r.interval_nonempty
  have ha : a ∈ I := left_mem_Icc.mpr hab.le
  have hb : b ∈ I := right_mem_Icc.mpr hab.le
  have kn : k ≠ 0 := by
    intro he
    subst k
    have c := r.smooth_gamma.continuousOn.mul
      ((r.smooth_g11.continuousOn.mul (cder r.smooth_g22 hab)).sub
        (r.smooth_g12.continuousOn.mul (cder r.smooth_g12 hab)))
    have ca : 0 ≤ current d a b a := by
      rcases axis_current r hk ha r.determinant_zero.1 with h|h
      · exact h.ge
      · rw [h]
        exact (mul_pos (r.gamma_positive a ha) r.simple_zeros.1).le
    have cb : current d a b b ≤ 0 := by
      rcases axis_current r hk hb r.determinant_zero.2 with h|h
      · exact h.le
      · rw [h]
        exact (mul_neg_of_pos_of_neg (r.gamma_positive b hb) r.simple_zeros.2).le
    obtain ⟨x,hx,hder⟩ := exists_hasDerivAt_eq_slope (current d a b)
      (fun y => -2*Λ*d.gamma y) hab c (current_deriv r v)
    have hpos : 0 < -2*Λ*d.gamma x :=
      mul_pos (mul_pos_of_neg_of_neg (by norm_num) hl) (r.gamma_positive x (Ioo_subset_Icc_self hx))
    rw [hder] at hpos
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cb.trans ca))
      (sub_nonneg.mpr hab.le))) hpos
  refine ⟨kn, ?_⟩
  intro x hx
  have hc : closure J = I := closure_Ioo hab.ne
  have nn : 0 ≤ d.g11 x := le_on_closure (f := fun _ => 0) (g := d.g11)
    (fun y hy => (r.angular_positive y hy).1.le)
    continuousOn_const (hc.symm ▸ r.smooth_g11.continuousOn) (hc.symm ▸ hx)
  refine nn.lt_of_ne ?_
  intro hz
  have hd : d.determinant x = 0 := by
    rcases hx.1.eq_or_lt with h|h
    · rw [← h]; exact r.determinant_zero.1
    rcases hx.2.eq_or_lt with h'|h'
    · rw [h']; exact r.determinant_zero.2
    exact False.elim ((r.angular_positive x ⟨h,h'⟩).1.ne hz)
  have hy := vanish hz.symm (show d.g11 x*d.g22 x - d.g12 x ^ 2 = 0 from hd)
  exact kn (by simpa [hz.symm, hy] using (twist_extension r hk hx).symm)

#print axioms current_deriv
#print axioms nonzero
end PC3461.NegativeTwist
end
