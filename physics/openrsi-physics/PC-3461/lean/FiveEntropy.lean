import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- The weighted entropy estimate of FIVE_JACOBI.md. The underlying measure
can include a nonconstant density. No bound on the unprojected field is used. -/
open Set MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Five

def factor (c : ℝ) := 1 + c / (3 * (1 - c))
def dual (x : ℝ) := (1+x) * Real.log (1+x) - x
def remainder (x : ℝ) := Real.exp x - 1 - x

variable {c : ℝ}

private theorem factor_ge (hc : 0 ≤ c) (hu : c < 1) : 1 ≤ factor c := by
  unfold factor
  exact le_add_of_nonneg_right (div_nonneg hc (by linarith))

private theorem dual_deriv {x : ℝ} (hx : 0 < 1+x) :
    HasDerivAt dual (Real.log (1+x)) x := by
  have h := (hasDerivAt_id' x).const_add 1
  convert (h.mul (h.log hx.ne')).sub (hasDerivAt_id' x) using 1
  · rfl
  field_simp
  ring

private theorem log_lower (hu : c < 1) {x : ℝ} (hx : x ∈ Icc (-c) 0) :
    0 ≤ Real.log (1+x) - x + x^2/(2*(1-c)) := by
  let d := fun t : ℝ => Real.log (1+t) - t + t^2/(2*(1-c))
  have hc : 0 < 1 - c := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc (-c) 0) :
      HasDerivAt d (t*(t+c)/((1+t)*(1-c))) t := by
    have h : 0 < 1+t := by linarith [ht.1]
    have e := ((hasDerivAt_id' t).const_add 1).log h.ne'
    convert (e.sub (hasDerivAt_id' t)).add ((hasDerivAt_pow 2 t).div_const (2*(1-c))) using 1
    norm_num
    field_simp
    ring
  have hm : AntitoneOn d (Icc (-c) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h : t ∈ Icc (-c) 0 := interior_subset ht
    rw [(hd t h).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h.2
      (by linarith [h.1])) (mul_nonneg (by linarith [h.1]) hc.le)
  simpa [d] using hm hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2

/-- The coefficient 1/3 in the correction follows by two integrations
of the derivative error on the negative half interval. -/
theorem dual_upper (hc : 0 ≤ c) (hu : c < 1) {x : ℝ} (hx : -c ≤ x) :
    dual x ≤ factor c * x^2 / 2 := by
  have h0 : 0 < 1-c := by linarith
  rcases le_total x 0 with h|h
  · let d := fun t : ℝ => dual t - t^2/2 + t^3/(6*(1-c))
    have hd (t : ℝ) (ht : t ∈ Icc (-c) 0) :
        HasDerivAt d (Real.log (1+t) - t + t^2/(2*(1-c))) t := by
      have e := dual_deriv (x := t) (by linarith [ht.1])
      convert (e.sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const (6*(1-c))) using 1
      norm_num
      field_simp
      ring
    have hm : MonotoneOn d (Icc (-c) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact log_lower hu (interior_subset ht)
    have e : d x ≤ 0 := by
      simpa [show d 0 = 0 by simp [d,dual]] using
        hm (show x ∈ Icc (-c) 0 from ⟨hx,h⟩) ⟨hx.trans h,le_rfl⟩ h
    dsimp [d] at e
    have eq : factor c * x^2 / 2 = x^2/2 - x^3/(6*(1-c)) + (x+c)*x^2/(6*(1-c)) := by
      unfold factor
      field_simp
      ring
    rw [eq]
    have hp : 0 ≤ x+c := by linarith
    linarith [show 0 ≤ (x+c)*x^2/(6*(1-c)) by positivity]
  · let d := fun t : ℝ => dual t - t^2/2
    have hd (t : ℝ) (ht : t ∈ Ici 0) : HasDerivAt d (Real.log (1+t) - t) t := by
      have e := dual_deriv (x := t) (by linarith [mem_Ici.mp ht])
      convert e.sub ((hasDerivAt_pow 2 t).div_const 2) using 1
      norm_num
    have hm : AntitoneOn d (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have hp : 0 ≤ t := interior_subset ht
      rw [(hd t hp).deriv]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1+t by linarith)]
    have e : d x ≤ 0 := by
      simpa [show d 0 = 0 by simp [d,dual]] using hm (show 0 ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl) h h
    dsimp [d] at e
    linarith [mul_le_mul_of_nonneg_right (factor_ge hc hu) (sq_nonneg x)]

/-- Fenchel inequality at the test value q / factor c. -/
theorem entropy (hc : 0 ≤ c) (hu : c < 1) {q : ℝ} (hq : -c ≤ q) (y : ℝ) :
    2 * q * y - q^2 ≤ 2 * factor c * remainder y := by
  have hf := factor_ge hc hu
  have hf' : 0 < factor c := by linarith
  let x := q / factor c
  have hx : -c ≤ x := by
    apply (le_div_iff₀ hf').mpr
    linarith [mul_le_mul_of_nonneg_left hf hc]
  have hp : 0 < 1+x := by linarith
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - Real.log (1+x))) hp.le
  rw [Real.exp_sub, Real.exp_log hp, mul_div_cancel₀ _ hp.ne'] at e
  have h : x * y - factor c * x^2 / 2 ≤ remainder y := by
    have he := dual_upper hc hu hx
    unfold dual at he
    unfold remainder
    linarith
  have eq : 2*q*y-q^2 = 2 * factor c * (x*y - factor c*x^2/2) := by
    dsimp [x]
    field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n f : Ω → ℝ} {u v M : ℝ}

/-- In the chart the two modes are p/t and η in measure t dX/2.
The mode norms need only an upper bound. -/
structure Modes (μ : Measure Ω) (p n : Ω → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  pp : Integrable (fun a => (p a)^2) μ
  nn : Integrable (fun a => (n a)^2) μ
  pn : Integrable (fun a => p a*n a) μ
  first : (∫ a, (p a)^2 ∂μ) ≤ M
  second : (∫ a, (n a)^2 ∂μ) ≤ M
  orth : (∫ a, p a*n a ∂μ) = 0

structure Moments (μ : Measure Ω) (p n f : Ω → ℝ) (u v : ℝ) : Prop where
  pf : Integrable (fun a => p a*f a) μ
  nf : Integrable (fun a => n a*f a) μ
  first : (∫ a, p a*f a ∂μ) = u
  second : (∫ a, n a*f a ∂μ) = v

/-- Test with a scalar multiple of the unnormalized linear combination.
Its integrated gain is at least M times the sum of squared moments. -/
theorem gain (h : Modes μ p n M) (b : Moments μ p n f u v)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (he : ∀ᵐ a ∂μ, 2*M*(u*p a+v*n a)*f a - (u*p a+v*n a)^2 ≤ g a) :
    M*(u^2+v^2) ≤ ∫ a, g a ∂μ := by
  have eq : ∀ᵐ a ∂μ, (2*M*u)*(p a*f a) + (2*M*v)*(n a*f a) -
      (u^2*(p a)^2 + v^2*(n a)^2 + (2*u*v)*(p a*n a)) ≤ g a := by
    filter_upwards [he] with a ha
    linarith
  have h₁ := b.pf.const_mul (2*M*u)
  have h₂ := b.nf.const_mul (2*M*v)
  have h₃ := h.pp.const_mul (u^2)
  have h₄ := h.nn.const_mul (v^2)
  have h₅ := h.pn.const_mul (2*u*v)
  have hm := integral_mono_ae ((h₁.add h₂).sub ((h₃.add h₄).add h₅)) hg eq
  rw [integral_sub' (h₁.add h₂) ((h₃.add h₄).add h₅), integral_add' h₁ h₂,
    integral_add' (h₃.add h₄) h₅, integral_add' h₃ h₄] at hm
  simp only [integral_const_mul, b.first, b.second, h.orth] at hm
  linarith [mul_le_mul_of_nonneg_left h.first (sq_nonneg u),
    mul_le_mul_of_nonneg_left h.second (sq_nonneg v)]

theorem bessel (h : Modes μ p n M) (b : Moments μ p n f u v)
    (hf : Integrable (fun a => (f a)^2) μ) :
    u^2+v^2 ≤ M * ∫ a, (f a)^2 ∂μ := by
  have hm := gain h b (hf.const_mul (M^2)) (by
    filter_upwards with a
    linarith [sq_nonneg (M*f a - u*p a - v*n a)])
  rw [integral_const_mul] at hm
  apply le_of_mul_le_mul_left _ h.pos
  linarith

/-- A two-mode entropy estimate from a uniform evaluation bound and L² energy.
This test uses the common upper bound M for the squared norms instead of
inverting the Gram matrix. -/
theorem weighted (h : Modes μ p n M) (b : Moments μ p n f u v)
    (hf : Integrable (fun a => (f a)^2) μ)
    (hr : Integrable (fun a => remainder (f a)) μ) (hc : 0 ≤ c) (hu : c < 1)
    {B : ℝ} (hb : ∀ᵐ a ∂μ, (p a)^2 + (n a)^2 ≤ B)
    (clip : (∫ a, (f a)^2 ∂μ) * B ≤ M*c^2) :
    u^2+v^2 ≤ 2 * factor c * M * ∫ a, remainder (f a) ∂μ := by
  have e : ∀ᵐ a ∂μ, 2*M*(u*p a+v*n a)*f a - (u*p a+v*n a)^2 ≤
      2 * factor c * M^2 * remainder (f a) := by
    filter_upwards [hb] with a ha
    have hm := h.pos
    have e₁ := mul_le_mul (bessel h b hf) ha (by positivity)
      ((show 0 ≤ u^2 + v^2 by positivity).trans (bessel h b hf))
    have e₂ : (u*p a+v*n a)^2 ≤ (M*c)^2 := by
      linarith [mul_le_mul_of_nonneg_left clip hm.le, sq_nonneg (u*n a-v*p a)]
    have e₃ := abs_le.mp (abs_le_of_sq_le_sq e₂ (by positivity))
    have he := entropy hc hu (q := (u*p a+v*n a)/M)
      ((le_div_iff₀ hm).mpr (by linarith)) (f a)
    field_simp at he
    linarith
  have hs := gain h b (hr.const_mul (2*factor c*M^2)) e
  rw [integral_const_mul] at hs
  apply le_of_mul_le_mul_left _ h.pos
  linarith

#print axioms dual_upper
#print axioms entropy
#print axioms gain
#print axioms bessel
#print axioms weighted
end PC3461.Projection.Five
end
