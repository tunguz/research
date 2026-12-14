import FiveEntropy

/- The final two order-five refinements in FIVE_JACOBI.md. The Jacobi
inequality, change of measure, flux and Green bounds are external inputs.
The dual estimate, moment reduction and final radii are proved here. -/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Five

def scale : ℝ := 5/104
def coeff : ℝ := 3120/1349

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p n f v j : Ω → ℝ}
    {σ s Y W V Z M c : ℝ}

/-- Uniform L² input and integrability of the exponential error.
The same bound is valid for f, v and ζ. -/
structure Field (μ : Measure Ω) (f : Ω → ℝ) (σ : ℝ) : Prop where
  sq : Integrable (fun a => (f a)^2) μ
  err : Integrable (fun a => remainder (f a)) μ
  energy : (∫ a, (f a)^2 ∂μ) ≤ ((44/5)*scale*σ)^2

/-- Supply the two moments of each field in the weighted measure. Here
j is the unshifted ζ, W is the first moment of U and V is its second. -/
structure Profile (μ : Measure Ω) (p n f v j : Ω → ℝ) (σ s Y W V : ℝ) : Prop where
  nonneg : 0 ≤ σ
  F : Field μ f σ
  L : Field μ v σ
  J : Field μ j σ
  mf : Moments μ p n f (scale*s) (scale*Y)
  mv : Moments μ p n v (scale*(W-3*s)) (scale*(V-3*Y))
  mj : Moments μ p n j (scale*(3*s-2*W)) (scale*(3*Y-2*V))
  total : 3*(∫ a, remainder (f a) ∂μ) + 2*(∫ a, remainder (v a) ∂μ) +
    (∫ a, remainder (j a) ∂μ) ≤ 3*coeff*scale^2*σ^2

structure Bound (μ : Measure Ω) (p n : Ω → ℝ) (M : ℝ) : Prop extends Modes μ p n M where
  eval : ∀ᵐ a ∂μ, (p a)^2+(n a)^2 ≤ 3*M^2+17

/-- Two square completions combine all three projected entropy estimates. -/
theorem quadratic (h : Profile μ p n f v j σ s Y W V) (b : Bound μ p n M)
    (hc : 0 ≤ c) (hu : c < 1)
    (clip : ((44/5)*scale*σ)^2*(3*M^2+17) ≤ M*c^2) :
    3*s^2 + 15*(Y-2*V/5)^2 ≤ 3*coeff*M*factor c*σ^2 := by
  have one {g : Ω → ℝ} {u w : ℝ} (e : Field μ g σ) (m : Moments μ p n g u w) :=
    weighted b.toModes m e.sq e.err hc hu b.eval
      ((mul_le_mul_of_nonneg_right e.energy (by positivity)).trans clip)
  have hf := one h.F h.mf
  have hv := one h.L h.mv
  have hj := one h.J h.mj
  have hp : 0 < factor c := by
    have hh : 0 < 1-c := by linarith
    unfold factor
    positivity
  have hm := b.pos
  have he := mul_le_mul_of_nonneg_left h.total (show 0 ≤ 2*factor c*M by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*scale^2 by unfold scale; norm_num)
  linarith only [hf,hv,hj,he,sq_nonneg (scale*(W-2*s)),sq_nonneg (scale*V)]

/-- A scalar fourth-power barrier. Maximizing it in σ² will bound
the full two-mode radius independently of where σ lies. -/
theorem barrier {y d u E : ℝ}
    (hy : y*σ^2 ≤ Y) (hv : V ≤ u*σ^2) (hz : |Z-Y| ≤ d*σ^2)
    (he : 3*s^2 + 15*(Y-2*V/5)^2 ≤ E*σ^2)
    (ha : 0 ≤ y-2*u/5) (hd : 0 ≤ y) (hg : 3*(y+d) ≤ 15*(y-2*u/5)) :
    3*(s^2+Z^2) ≤ E*σ^2 - (15*(y-2*u/5)^2-3*(y+d)^2)*σ^4 := by
  have hp := sq_nonneg σ
  have hv' : (Y-2*u/5*σ^2)^2 ≤ (Y-2*V/5)^2 := by
    apply sq_le_sq' <;> linarith [mul_nonneg ha hp]
  have hz' : Z^2 ≤ (Y+d*σ^2)^2 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hz
    apply sq_le_sq' <;> linarith [mul_nonneg hd hp]
  have hdif := sub_nonneg.mpr hy
  have hr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hp) hdif
  linarith only [hr,he,hv',hz',sq_nonneg (Y-y*σ^2)]

theorem sigma_lt {y u E z : ℝ}
    (hy : y*σ^2 ≤ Y) (hv : V ≤ u*σ^2)
    (he : 3*s^2 + 15*(Y-2*V/5)^2 ≤ E*σ^2)
    (ha : 0 < y-2*u/5) (hz : 0 < z) (cut : E < 15*(y-2*u/5)^2*z^2) :
    σ < z := by
  by_contra! hm
  have hp : 0 < σ^2 := sq_pos_of_pos (hz.trans_le hm)
  have hs := (sq_le_sq₀ hz.le (hz.le.trans hm)).mpr hm
  have hev : ((y-2*u/5)*σ^2)^2 ≤ (Y-2*V/5)^2 := by
    apply sq_le_sq' <;> linarith [mul_pos ha hp]
  have hq := mul_lt_mul_of_pos_right
    (cut.trans_le (mul_le_mul_of_nonneg_left hs (by positivity))) hp
  linarith only [hq,he,hev,sq_nonneg s]

theorem radius_lt {E B z : ℝ} (hb : 0 < B) (hz : 0 < z)
    (he : 3*(s^2+Z^2) ≤ E*σ^2-B*σ^4) (cut : E^2 < 12*B*z^2) :
    √(s^2+Z^2) < z := by
  apply (Real.sqrt_lt (by positivity) hz.le).mpr
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 12*B by positivity)
  linarith only [cut,mul_le_mul_of_nonneg_left he hb.le,sq_nonneg (E-2*B*σ^2)]

/-- First refinement with the rounded bounds M ≤ 1.176, u ≤ 2.49.
The common-norm test permits clip = 0.16. -/
theorem first (h : Profile μ p n f v j σ s Y W V)
    (hσ : σ ≤ 87/1000) (hy : (98/5)*σ^2 ≤ Y)
    (b : Bound μ p n (1176/1000)) (hv : V ≤ (249/100)*σ^2) :
    σ < 42/1000 := by
  have hs := (sq_le_sq₀ h.nonneg (show (0:ℝ) ≤ 87/1000 by norm_num)).mpr hσ
  have he := quadratic h b (c := 16/100) (by norm_num) (by norm_num)
    (by unfold scale; linarith only [hs])
  exact sigma_lt hy hv he (by norm_num) (by norm_num) (by norm_num [coeff,factor])

/-- Second refinement uses M ≤ 1.077, u ≤ 2.01, d ≤ 2.89,
and clip = 0.08. The real chart radius is 0.037. -/
theorem second (h : Profile μ p n f v j σ s Y W V)
    (hσ : σ ≤ 42/1000) (hy : (98/5)*σ^2 ≤ Y)
    (b : Bound μ p n (1077/1000)) (hv : V ≤ (201/100)*σ^2)
    (hz : |Z-Y| ≤ (289/100)*σ^2) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 362/10000 := by
  have hs := (sq_le_sq₀ h.nonneg (show (0:ℝ) ≤ 42/1000 by norm_num)).mpr hσ
  have he := quadratic h b (c := 8/100) (by norm_num) (by norm_num)
    (by unfold scale; linarith only [hs])
  have hb := barrier hy hv hz he (by norm_num) (by norm_num) (by norm_num)
  exact ⟨sigma_lt hy hv he (by norm_num) (by norm_num) (by norm_num [coeff,factor]),
    radius_lt (by norm_num) (by norm_num) hb (by norm_num [coeff,factor])⟩

/-- Once the first three Jacobi updates give σ ≤ 0.087, only the
displayed mode, flux and moment bounds are required at the two scales. -/
theorem capture (h : Profile μ p n f v j σ s Y W V)
    (hσ : σ ≤ 87/1000) (hy : (98/5)*σ^2 ≤ Y)
    (b : Bound μ p n (1176/1000)) (hv : V ≤ (249/100)*σ^2)
    (refine₂ : σ < 42/1000 → Bound μ p n (1077/1000) ∧
      V ≤ (201/100)*σ^2 ∧ |Z-Y| ≤ (289/100)*σ^2) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 362/10000 := by
  have hs := first h hσ hy b hv
  obtain ⟨b₂, hv₂, hz⟩ := refine₂ hs
  exact second h hs.le hy b₂ hv₂ hz

#print axioms quadratic
#print axioms barrier
#print axioms sigma_lt
#print axioms radius_lt
#print axioms first
#print axioms second
#print axioms capture
end PC3461.Projection.Five
end
