import FiveJacobi

/- The wider order-five cap. Retaining the absolute error in the Jacobi
reserve permits the same two weighted windows as in FiveJacobi. -/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Five

variable {σ D W₀ T₀ R Y V Z s : ℝ}

def shift : ℝ := 455/1000000

theorem shiftedResonant (hσ : 1/100 ≤ σ)
    (h : Comparison σ D W₀ T₀ R (1/100000)) :
    0 < T₀ ∧ (48675/10000)*σ^2-1103/10000000 ≤ R := by
  have hs := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hσ
  have hl : (2910208/369265)*scale*((48675/10000)*σ^2-1103/10000000) ≤ D := by
    apply le_trans _ h.reserve
    unfold scale coeff
    linarith only [hs]
  have hd : 0 < D := by
    unfold scale at hl
    linarith only [hl,hs]
  have hp : 0 < T₀ := by
    by_contra! ht
    have e := le_antisymm ht h.nn
    have hh := h.nodal
    rw [e,zero_mul] at hh
    exact (mul_pos hd h.total).not_ge hh
  have e := (mul_le_mul_of_nonneg_left h.top hd.le).trans h.nodal
  have hr : D ≤ (2910208/369265)*scale*R := by
    rw [mul_comm D] at e
    exact le_of_mul_le_mul_left e hp
  exact ⟨hp, le_of_mul_le_mul_left (hl.trans hr) (by unfold scale; norm_num)⟩

theorem shiftedLower (hσ : 1/100 ≤ σ)
    (hr : (48675/10000)*σ^2-1103/10000000 ≤ R)
    (hf : √17 * (R-coeff*scale*σ^2) ≤ Y) : (98/5)*σ^2-shift ≤ Y := by
  have he : (4123/1000:ℝ) ≤ √17 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh : 0 ≤ R-coeff*scale*σ^2 := by
    unfold coeff scale
    linarith only [hr,(sq_le_sq₀ (by norm_num) (by linarith)).mpr hσ]
  have hl := (mul_le_mul_of_nonneg_right he hh).trans hf
  unfold coeff scale at hl
  unfold shift
  linarith only [hl,hr,sq_nonneg σ]

private theorem improveShift {B x : ℝ}
    (hr : (48675/10000)*σ^2-1103/10000000 ≤ R) (hb : R^2 ≤ B*σ^2)
    (hx : 0 < x) (hp : 0 < (48675/10000)*x^2-1103/10000000)
    (hc : B*x^2 < ((48675/10000)*x^2-1103/10000000)^2) : σ < x := by
  by_contra! hm
  have hs := (sq_le_sq₀ hx.le (hx.le.trans hm)).mpr hm
  have hu : ((48675/10000)*x^2-1103/10000000)*σ ≤ R*x := by
    have hq := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) hx.le) (hx.le.trans hm)
    linarith only [mul_le_mul_of_nonneg_right hr hx.le,hq,hm]
  have hq := mul_pos hp (hx.trans_le hm)
  have he := (sq_le_sq₀ hq.le (hq.le.trans hu)).mpr hu
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg x),
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos (hx.trans_le hm))]

theorem shiftedUpdates (hr : (48675/10000)*σ^2-1103/10000000 ≤ R)
    (h : Cauchy σ R) : σ < 87/1000 := by
  have h₀ : σ < 321/1000 :=
    improveShift hr h.initial (by norm_num) (by norm_num) (by norm_num [scale,coeff])
  have step (a b x : ℝ) (hz : σ < a) (hq : kernel a ≤ b) (hx : 0 < x)
      (hp : 0 < (48675/10000)*x^2-1103/10000000)
      (hc : coeff*(density a b+17*(8/5)*scale*a)/17*x^2 <
        ((48675/10000)*x^2-1103/10000000)^2) : σ < x :=
    improveShift hr (by linarith only [h.update a b hz.le hq]) hx hp hc
  have h₁ := step (321/1000) (1172/1000) (116/1000) h₀
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])
  have h₂ := step (116/1000) (958/1000) (90/1000) h₁
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])
  exact step (90/1000) (931/1000) (87/1000) h₂
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])

/-- Keep the nonnegative remainder 12*(Y-y*σ²)² until the end.
Only a linear loss in the absolute offset is then needed. -/
theorem shiftedBarrier {y d u E e : ℝ}
    (hy : y*σ^2-e ≤ Y) (hv : V ≤ u*σ^2) (hz : |Z-Y| ≤ d*σ^2)
    (he : 3*s^2 + 15*(Y-2*V/5)^2 ≤ E*σ^2)
    (ha : 0 ≤ Y-2*u/5*σ^2) (hd : 0 ≤ Y) (hg : 3*(y+d) ≤ 15*(y-2*u/5)) :
    3*(s^2+Z^2) ≤ (E+(30*(y-2*u/5)-6*(y+d))*e)*σ^2 -
      (15*(y-2*u/5)^2-3*(y+d)^2)*σ^4 := by
  have hv' : (Y-2*u/5*σ^2)^2 ≤ (Y-2*V/5)^2 := by
    apply sq_le_sq' <;> linarith
  have hz' : Z^2 ≤ (Y+d*σ^2)^2 := by
    obtain ⟨hl,hh⟩ := abs_le.mp hz
    apply sq_le_sq' <;> linarith
  have hr := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg σ)) (sub_nonneg.mpr hy)
  linarith only [hr,he,hv',hz',sq_nonneg (Y-y*σ^2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p n f v j : Ω → ℝ} {W : ℝ}

theorem shiftedCapture (h : Profile μ p n f v j σ s Y W V)
    (hl : 1/100 ≤ σ) (hu : σ ≤ 87/1000) (hy : (98/5)*σ^2-shift ≤ Y)
    (hf : Flux μ p n σ V Z Y) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 37/1000 := by
  have h₁ : σ < 42/1000 := by
    obtain ⟨b,hv⟩ := coarse hf hu
    have hs := (sq_le_sq₀ h.nonneg (by norm_num)).mpr hu
    have he := quadratic h b (c := 16/100) (by norm_num) (by norm_num)
      (by unfold scale; linarith only [hs])
    by_contra! hm
    have hy' : (1934/100)*σ^2 ≤ Y := by
      unfold shift at hy
      linarith only [hy,(sq_le_sq₀ (by norm_num) h.nonneg).mpr hm]
    exact hm.not_gt (sigma_lt hy' hv he (by norm_num) (by norm_num) (by norm_num [coeff,factor]))
  obtain ⟨b,hv,hz⟩ := refined hf h₁
  have hs := (sq_le_sq₀ h.nonneg (by norm_num)).mpr h₁.le
  have he := quadratic h b (c := 78/1000) (by norm_num) (by norm_num)
    (by unfold scale; linarith only [hs])
  have hp := (sq_le_sq₀ (by norm_num) h.nonneg).mpr hl
  constructor
  · by_contra! hm
    have hy' : (193/10)*σ^2 ≤ Y := by
      unfold shift at hy
      linarith only [hy,(sq_le_sq₀ (by norm_num) h.nonneg).mpr hm]
    exact hm.not_gt (sigma_lt hy' hv he (by norm_num) (by norm_num) (by norm_num [coeff,factor]))
  · have hh := hy
    unfold shift at hh
    have hb := shiftedBarrier hy hv hz he (by linarith only [hh,hp])
      (by linarith only [hh,hp]) (by norm_num)
    exact radius_lt (by norm_num) (by norm_num) hb (by norm_num [coeff,factor,shift])

/-- Full cap of width 10⁻⁵ in the scaled logarithmic variable.
The smaller σ case uses a norm estimate at z = 0.01. -/
theorem fullRadius (h : Profile μ p n f v j σ s Y W V)
    (small : σ < 1/100 → (1-kernel (1/100)*(1/100))*(s^2+Z^2) ≤
      coeff*(1+kernel (1/100)*(1/100))*σ^2)
    (large : 1/100 ≤ σ → ∃ D W₀ T₀ R, Comparison σ D W₀ T₀ R (1/100000) ∧
      Cauchy σ R ∧ √17 * (R-coeff*scale*σ^2) ≤ Y ∧ Flux μ p n σ V Z Y) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 37/1000 := by
  rcases lt_or_ge σ (1/100) with hs|hs
  · have hk : kernel (1/100) ≤ 85/100 := by
      apply kernel_le <;> norm_num [scale,coeff]
    have hh := small hs
    unfold coeff at hh
    have hp : 0 ≤ s^2+Z^2 := by positivity
    have hσ := (sq_lt_sq₀ h.nonneg (by norm_num)).mpr hs
    refine ⟨by linarith, (Real.sqrt_lt hp (by norm_num)).mpr ?_⟩
    linarith only [hh,hσ,mul_le_mul_of_nonneg_right hk hp,
      mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  · obtain ⟨D,W₀,T₀,R,hc,hu,hy,hf⟩ := large hs
    have hr := (shiftedResonant hs hc).2
    exact shiftedCapture h hs (shiftedUpdates hr hu).le (shiftedLower hs hr hy) hf

#print axioms shiftedResonant
#print axioms shiftedLower
#print axioms shiftedUpdates
#print axioms shiftedBarrier
#print axioms shiftedCapture
#print axioms fullRadius
end PC3461.Projection.Five
end
