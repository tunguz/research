import OneCells

/- End-to-end order-one variance implication from the two-mode
inequalities, complementary mode estimates and degree-34 jet data.
Neither the existence of these inputs nor the low-mean disk argument
is assumed to be verified by this file. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.One

variable {h n v s z x β l j : ℝ}

/-- Sharper complementary estimate and denominator perturbation.
The input v is the norm of the complementary mode. -/
theorem initial (hn : 0 ≤ n) (hn' : n ≤ budget) (hh : 0 ≤ h) (hh' : h ≤ 107/1000)
    (hv : 0 ≤ v) (mode : v ≤ 108/100*n + (305/100*n+221/100*h)*v)
    (perturb : β^2 ≤ (408/1000)^2*(n^2+h^2)*(1+v^2)) :
    v ≤ 823/1000 ∧ |β| ≤ 109/1000 := by
  have vu : v ≤ 823/1000 := by
    unfold budget at hn'
    linarith only [mode,hn',mul_le_mul_of_nonneg_right hn' hv,mul_le_mul_of_nonneg_right hh' hv]
  have n2 := (sq_le_sq₀ hn (hn.trans hn')).mpr hn'
  have h2 := (sq_le_sq₀ hh (hh.trans hh')).mpr hh'
  have v2 := (sq_le_sq₀ hv (hv.trans vu)).mpr vu
  have le := mul_le_mul (add_le_add n2 h2) (add_le_add_right v2 1)
    (by positivity) (by positivity : 0 ≤ budget^2+(107/1000:ℝ)^2)
  refine ⟨vu, (sq_le_sq₀ (abs_nonneg β) (by norm_num)).mp ?_⟩
  rw [sq_abs]
  unfold budget at le
  linarith only [le,perturb]

/-- The norm budget uses the true fourth coefficient z(1+β).
The square (βz)² occurs also in x², so we subtract it once. -/
theorem radius (ns : n^2 ≤ budget^2) (hb : |β| ≤ 109/1000)
    (cost : s^2+(z*(1+β))^2+x^2-(z*β)^2 ≤ n^2) :
    s^2 + 782/1000*z^2 + x^2 ≤ budget^2 ∧ s^2+z^2 ≤ (1/5:ℝ)^2 := by
  have sum : s^2+782/1000*z^2+x^2 ≤ budget^2 := by
    linarith only [ns,cost,mul_le_mul_of_nonneg_right (abs_le.mp hb).1 (sq_nonneg z)]
  refine ⟨sum,?_⟩
  unfold budget at sum
  linarith only [sum,sq_nonneg x,sq_nonneg s]

/-- Completing the square for the mean polynomial after the error test. -/
theorem polynomial (nz : 0 ≤ z) (hl : l ≤ 1308/10000)
    (poly : j ≤ l*z-284/1000*z^2+2/1000) (err : |h-j| ≤ tol) :
    h < 196/10000 := by
  unfold tol at err
  linarith only [mul_le_mul_of_nonneg_right hl nz,poly,(abs_le.mp err).2,
    sq_nonneg (z-327/1420)]

/-- The linear coefficient and polynomial bound, and pointwise operator
estimates and residuals needed before the finite box check.
s,z are absolute parameter values. -/
def TaylorData (s z x v h : ℝ) : Prop :=
  ∃ p r u w j l : ℝ, l ≤ 1308/10000 ∧ j ≤ l*z-284/1000*z^2+2/1000 ∧
    (s^2+782/1000*z^2+x^2 ≤ budget^2 → v ≤ 823/1000 →
      Profile .variance s z x v p r u w |h-j|)

/-- Normalization and real operator information at means between the
two cutoffs. Existence of the real chart is not required in this range. -/
def ModeData (n h : ℝ) : Prop :=
  ∃ s z x v β : ℝ, 0 ≤ z ∧ 0 ≤ v ∧
    v ≤ 108/100*n + (305/100*n+221/100*h)*v ∧
    β^2 ≤ (408/1000)^2*(n^2+h^2)*(1+v^2) ∧
    s^2+(z*(1+β))^2+x^2-(z*β)^2 ≤ n^2 ∧
    (s^2+z^2 ≤ (1/5:ℝ)^2 → TaylorData s z x v h)

theorem variance {x₃ x₄ c₃₃ c₃₄ c₄₄ B : ℝ} (hn : 0 ≤ n)
    (test : Test h n x₃ x₄ c₃₃ c₃₄ c₄₄ B)
    (data : n ≤ budget → 196/10000 < h → h < 107/1000 → ModeData n h)
    (small : n ≤ budget) : h ≤ 196/10000 := by
  have n2 := (sq_le_sq₀ hn (hn.trans small)).mpr small
  have high := meanBarrier test n2
  by_contra! low
  obtain ⟨s,z,x,v,β,nz,nv,mode,perturb,cost,hd⟩ := data small low high
  obtain ⟨vu,hb⟩ := initial hn small (by linarith only [low]) high.le nv mode perturb
  obtain ⟨sum,sz⟩ := radius n2 hb cost
  obtain ⟨_,_,_,_,_,_,hl,poly,hp⟩ := hd sz
  have upper : z ≤ 1/5 := (sq_le_sq₀ nz (by norm_num)).mp
    (by linarith only [sz,sq_nonneg s])
  exact low.not_ge (polynomial nz hl poly (Grid.residual (hp sum vu) upper).2.2).le

theorem outside {x₃ x₄ c₃₃ c₃₄ c₄₄ B σ ω : ℝ} (hn : 0 ≤ n)
    (test : Test h n x₃ x₄ c₃₃ c₃₄ c₄₄ B)
    (data : n ≤ budget → 196/10000 < h → h < 107/1000 → ModeData n h)
    (away : 196/10000 < h) (sd : σ = (5/26)*(7/26)*n) (osc : 2*σ ≤ ω) :
    budget < n ∧ 906/100000 < σ ∧ 1812/100000 < ω := by
  have hl : budget < n := lt_of_not_ge (fun hm => away.not_ge (variance hn test data hm))
  refine ⟨hl,?_⟩
  unfold budget at hl
  constructor <;> linarith only [hl,sd,osc]

#print axioms initial
#print axioms radius
#print axioms polynomial
#print axioms variance
#print axioms outside
end PC3461.Projection.One
