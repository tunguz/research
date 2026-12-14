import FiveProjection

/- Numeric part of the order-five Jacobi argument. The matrix sign
tests and the profile estimates feeding these inequalities are external.
Here R = ⟨t η e⟩/(b√17), D is the mean reserve, W₀ the total weighted
sum of squares and T₀ the square of the top coefficient. -/
open MeasureTheory
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Five

variable {σ D W₀ T₀ R Y V Z s z q M g : ℝ}

structure Comparison (σ D W₀ T₀ R : ℝ) (r : ℝ := 1/1000000000) : Prop where
  total : 0 < W₀
  top : T₀ ≤ W₀
  nn : 0 ≤ T₀
  reserve : scale^2*(345*coeff*σ^2-(345*coeff+1010)*r) ≤ D
  nodal : D*W₀ ≤ T₀*((2910208/369265)*scale*R)

/-- The reserve pays for the angular shift even at the lower cutoff. -/
theorem resonant (hσ : 3/1000 ≤ σ) (h : Comparison σ D W₀ T₀ R) :
    0 < T₀ ∧ (4866/1000)*σ^2 ≤ R := by
  have hl : (2910208/369265)*scale*((4866/1000)*σ^2) ≤ D := by
    apply le_trans _ h.reserve
    unfold scale coeff
    linarith only [(sq_le_sq₀ (by norm_num) (by linarith)).mpr hσ]
  have hs : 0 < σ := by linarith
  have hd : 0 < D := lt_of_lt_of_le (by unfold scale; positivity) hl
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

theorem lowerMoment (hr : (4866/1000)*σ^2 ≤ R)
    (hf : √17 * (R-coeff*scale*σ^2) ≤ Y) : (98/5)*σ^2 ≤ Y := by
  have he : (4123/1000:ℝ) ≤ √17 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh : 0 ≤ R-coeff*scale*σ^2 := by
    unfold coeff scale
    linarith only [hr,sq_nonneg σ]
  have hl := (mul_le_mul_of_nonneg_right he hh).trans hf
  unfold coeff scale at hl
  linarith only [hl,hr,sq_nonneg σ]

def kernel (z : ℝ) := (1-scale)*(z+√(4*coeff*(1/12+2/5*scale*z)))
def density (z q : ℝ) := (1+q*z)/max (18/25) (1-q*z)

/-- Squared Cauchy bounds with the unshifted and updated density estimates. -/
structure Cauchy (σ R : ℝ) : Prop where
  initial : R^2 ≤ coeff/(1-scale)*σ^2
  update : ∀ z q : ℝ, σ ≤ z → kernel z ≤ q →
    17*R^2 ≤ coeff*(density z q+17*(8/5)*scale*z)*σ^2

theorem kernel_le (h : 0 ≤ q/(1-scale)-z)
    (e : 4*coeff*(1/12+2/5*scale*z) ≤ (q/(1-scale)-z)^2) : kernel z ≤ q := by
  have he := (Real.sqrt_le_iff.mpr ⟨h,e⟩)
  unfold kernel
  rw [mul_comm]
  exact (le_div_iff₀ (by unfold scale; norm_num : 0 < 1-scale)).mp (by linarith)

private theorem improve {B x : ℝ} (hσ : 0 < σ)
    (hr : (4866/1000)*σ^2 ≤ R) (hb : R^2 ≤ B*σ^2)
    (hx : 0 < x) (hc : B < ((4866/1000)*x)^2) : σ < x := by
  by_contra! hm
  have e := (sq_le_sq₀ (by positivity) (by linarith [sq_nonneg σ])).mpr hr
  have hh := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4866/1000 by norm_num)
  have hl := (sq_le_sq₀ (by positivity) (by positivity)).mpr hh
  linarith only [mul_lt_mul_of_pos_right (hc.trans_le hl) (sq_pos_of_pos hσ),e,hb]

/-- Three rational updates with outward rounded kernel constants. -/
theorem updates (hσ : 0 < σ) (hr : (4866/1000)*σ^2 ≤ R) (h : Cauchy σ R) :
    σ < 87/1000 := by
  have h₀ : σ < 321/1000 :=
    improve hσ hr h.initial (by norm_num) (by norm_num [scale,coeff])
  have step (a b x : ℝ) (hz : σ < a) (hq : kernel a ≤ b) (hx : 0 < x)
      (hc : coeff*(density a b+17*(8/5)*scale*a)/17 < ((4866/1000)*x)^2) : σ < x :=
    improve hσ hr (by linarith only [h.update a b hz.le hq]) hx hc
  have h₁ := step (321/1000) (1172/1000) (116/1000) h₀
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])
  have h₂ := step (116/1000) (958/1000) (90/1000) h₁
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])
  exact step (90/1000) (931/1000) (87/1000) h₂
    (by apply kernel_le <;> norm_num [scale,coeff]) (by norm_num)
    (by norm_num [scale,coeff,density,max_def])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p n f v j : Ω → ℝ} {W : ℝ}

/-- Constants may be rounded upwards. The squared inequality controls
the coefficient of σ in the bound for the logarithmic phase speed. -/
structure Window (σ z q M g : ℝ) : Prop where
  size : σ ≤ z
  level : z = 87/1000 ∨ z = 42/1000
  green : kernel z ≤ q
  gap : 2 < 72*(1-q*z)
  ratio : 1+q*z ≤ M*(1-q*z)
  pos : 0 ≤ g
  speed : 2*M^3*((1-scale)^2*(32/25)*coeff+q^2+2*q*z) ≤ 3*((1-q*z)*g)^2

/-- The input inequalities follow from the phase, kernel and flux
estimates in §3. Only the two indicated scales are used. -/
structure Flux (μ : Measure Ω) (p n : Ω → ℝ) (σ V Z Y : ℝ) : Prop where
  modes : ∀ z q M g : ℝ, Window σ z q M g → Bound μ p n M
  test : ∀ z q M g : ℝ, Window σ z q M g →
    (72*(1-q*z)-2)*V ≤ (6*√17+(73/10)*(1-q*z)*g*√(72*M))*σ^2
  change : ∀ z q M g : ℝ, Window σ z q M g →
    (1-q*z)^2*(Z-Y)^2 ≤ 4*q^2*M*coeff*σ^4

private theorem flux_bound (h : Flux μ p n σ V Z Y) (w : Window σ z q M g)
    {k u : ℝ} (hk : 0 ≤ k) (hk' : 72*M ≤ k^2)
    (hu : 6*(4124/1000)+(73/10)*(1-q*z)*g*k ≤ (72*(1-q*z)-2)*u) :
    V ≤ u*σ^2 := by
  have hs : √(17:ℝ) ≤ 4124/1000 := Real.sqrt_le_iff.mpr (by norm_num)
  have hh := Real.sqrt_le_iff.mpr ⟨hk,hk'⟩
  have hg := w.pos
  have hp : 0 < 1-q*z := by linarith [w.gap]
  have hm := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (73/10)*(1-q*z)*g by positivity)
  have hc : 6*√17+(73/10)*(1-q*z)*g*√(72*M) ≤ (72*(1-q*z)-2)*u := by
    linarith only [hu,hm,hs]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr w.gap)
  rw [← mul_assoc]
  exact (h.test z q M g w).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg σ))

theorem coarse (h : Flux μ p n σ V Z Y) (hs : σ ≤ 87/1000) :
    Bound μ p n (1176/1000) ∧ V ≤ (249/100)*σ^2 := by
  have w : Window σ (87/1000) (927/1000) (1176/1000) (218/100) :=
    ⟨hs,Or.inl rfl,by apply kernel_le <;> norm_num [scale,coeff],
      by norm_num, by norm_num, by norm_num, by norm_num [scale,coeff]⟩
  exact ⟨h.modes _ _ _ _ w,flux_bound h w (k := 9202/1000)
    (by norm_num) (by norm_num) (by norm_num)⟩

theorem refined (h : Flux μ p n σ V Z Y) (hs : σ < 42/1000) :
    Bound μ p n (1077/1000) ∧ V ≤ (201/100)*σ^2 ∧ |Z-Y| ≤ (289/100)*σ^2 := by
  have w : Window σ (42/1000) (88/100) (1077/1000) (1781/1000) :=
    ⟨hs.le,Or.inr rfl,by apply kernel_le <;> norm_num [scale,coeff],
      by norm_num, by norm_num, by norm_num, by norm_num [scale,coeff]⟩
  refine ⟨h.modes _ _ _ _ w,flux_bound h w (k := 8806/1000)
    (by norm_num) (by norm_num) (by norm_num),?_⟩
  apply abs_le_of_sq_le_sq _ (by positivity)
  have hc := h.change _ _ _ _ w
  unfold coeff at hc
  linarith only [hc,show 0 ≤ σ^4 by positivity]

/-- From the signed Jacobi comparison to a chart radius. The small case
only needs the unweighted norm estimate at z = 0.003. -/
theorem globalRadius (h : Profile μ p n f v j σ s Y W V)
    (small : σ < 3/1000 → (1-kernel (3/1000)*(3/1000))*(s^2+Z^2) ≤
      coeff*(1+kernel (3/1000)*(3/1000))*σ^2)
    (large : 3/1000 ≤ σ → ∃ D W₀ T₀ R, Comparison σ D W₀ T₀ R ∧
      Cauchy σ R ∧ √17 * (R-coeff*scale*σ^2) ≤ Y ∧ Flux μ p n σ V Z Y) :
    σ < 39/1000 ∧ √(s^2+Z^2) < 362/10000 := by
  rcases lt_or_ge σ (3/1000) with hs|hs
  · have hk : kernel (3/1000) ≤ 84/100 := by
      apply kernel_le <;> norm_num [scale,coeff]
    have hh := small hs
    unfold coeff at hh
    have hp : 0 ≤ s^2+Z^2 := by positivity
    have hσ := (sq_lt_sq₀ h.nonneg (by norm_num)).mpr hs
    refine ⟨by linarith, (Real.sqrt_lt hp (by norm_num)).mpr ?_⟩
    linarith only [hh,hσ,mul_le_mul_of_nonneg_right hk hp,
      mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  · obtain ⟨D,W₀,T₀,R,hc,hu,hy,hf⟩ := large hs
    have hr := (resonant hs hc).2
    have hz := (updates (by linarith) hr hu).le
    obtain ⟨b,hv⟩ := coarse hf hz
    exact capture h hz (lowerMoment hr hy) b hv (refined hf)

#print axioms resonant
#print axioms lowerMoment
#print axioms kernel_le
#print axioms updates
#print axioms coarse
#print axioms refined
#print axioms globalRadius
end PC3461.Projection.Five
end
