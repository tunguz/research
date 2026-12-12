import BifurcationUniform

/- Spin along the analytic resonance graph. At positive tilt each
of the two squared ratios strictly increases, whereas the homogeneous
factor is nonincreasing. This proves a nonzero derivative, stronger
than strict monotonicity. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def peak (m : ℝ) := 8*m^3*(1-m)^2*(1-2*m)
def gain₁ (b : ℝ) := 3*b/(1-b)
def gain₂ (b : ℝ) := 3*b/(2+b)
def spinAt (n : ℕ) (t : ℝ) := spin (graph n t) t

variable {n : ℕ} {m b t : ℝ}

theorem peak_d (x : ℝ) :
    HasDerivAt peak (8*x^2*(1-x)*(1-3*x)*(3-4*x)) x := by
  have d := hasDerivAt_id' x
  refine ((((d.fun_pow 3).const_mul 8).fun_mul ((d.const_sub 1).fun_pow 2)).fun_mul
    ((d.const_mul 2).const_sub 1)).congr_deriv ?_
  ring

theorem peak_mono : StrictMonoOn peak (Icc 0 (1/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold peak; fun_prop)
  rw [interior_Icc]
  intro y i
  rw [(peak_d y).deriv]
  have p : 0<1-y := by linarith [i.2]
  have q : 0<1-3*y := by linarith [i.2]
  have r : 0<3-4*y := by linarith [i.2]
  have := i.1
  positivity

theorem Region.unit (h : Region b t) : b<1 :=
  by have l := (abs_nonneg _).trans_lt h.width; unfold mid at l; linarith

theorem Region.product (h : Region b t) :
    spin b t=peak (mid b)*(1-(gain₁ b*t)^2)*(1-(gain₂ b*t)^2) := by
  rw [spin_eq]
  unfold peak mid gain₁ gain₂ Kerr.K
  have : 0<2+b := by linarith [h.pos]
  field_simp [(sub_pos.mpr h.unit).ne',this.ne']
  ring

theorem Region.gains (h : Region b t) (l : 0<t) :
    0<gain₁ b ∧ 0<gain₂ b ∧ 0<1-(gain₁ b*t)^2 ∧ 0<1-(gain₂ b*t)^2 := by
  have p := h.pos
  have q := sub_pos.mpr h.unit
  have u : 0<gain₁ b := div_pos (by positivity) q
  have v : 0<gain₂ b := by unfold gain₂; positivity
  have w := (le_abs_self _).trans_lt h.width
  unfold mid at w
  have a : gain₁ b*t<1 := by
    rw [gain₁,div_mul_eq_mul_div,div_lt_one q]
    linarith
  have d : gain₂ b*t<1 := by
    rw [gain₂,div_mul_eq_mul_div,div_lt_one (by positivity)]
    linarith
  exact ⟨u,v,by nlinarith [mul_pos u l],by nlinarith [mul_pos v l]⟩

theorem gain₁_d (p : b<1) : HasDerivAt gain₁ (3/(1-b)^2) b := by
  have d := hasDerivAt_id' b
  refine ((d.const_mul 3).fun_div (d.const_sub 1) (sub_pos.mpr p).ne').congr_deriv ?_
  ring

theorem gain₂_d (p : 0<b) : HasDerivAt gain₂ (6/(2+b)^2) b := by
  have d := hasDerivAt_id' b
  refine ((d.const_mul 3).fun_div (d.const_add 2) (by positivity)).congr_deriv ?_
  ring

theorem graph_d (i : t ∈ Ioo 0 (cut n)) : 0≤deriv (graph n) t := by
  have p : MonotoneOn (graph n) (Ioo 0 (cut n)) := by
    intro x a y c l
    have v := in_graph (tilts_iff.mpr (show |x| < cut n by rw [abs_of_pos a.1]; exact a.2))
    have w := in_graph (tilts_iff.mpr (show |y| < cut n by rw [abs_of_pos c.1]; exact c.2))
    exact v.mono w (by rw [abs_of_pos a.1,abs_of_pos c.1]; exact l)
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds i)]
  exact p.derivWithin_nonneg

theorem spinAt_analytic (i : t ∈ tilts n) : AnalyticAt ℝ (spinAt n) t := by
  have a := (in_graph i).analytic.1
  unfold spinAt spin Nodal.kerr nearP nearG mid
  fun_prop

theorem spinAt_d (i : t ∈ Ioo 0 (cut n)) : deriv (spinAt n) t<0 := by
  have j := tilts_iff.mpr (show |t| < cut n by rw [abs_of_pos i.1]; exact i.2)
  have v := (in_graph j).1
  have g := (in_graph j).analytic.1.differentiableAt.hasDerivAt
  have h := graph_d i
  have l := i.1
  have p := v.pos
  obtain ⟨s,w,y,z⟩ := v.gains l
  have d := ((g.const_sub 1).div_const 3)
  have k := (peak_d _).comp t d
  have a := ((gain₁_d v.unit).comp t g).fun_mul (hasDerivAt_id' t)
  have c := ((gain₂_d v.pos).comp t g).fun_mul (hasDerivAt_id' t)
  have f := (k.fun_mul ((a.fun_pow 2).const_sub 1)).fun_mul ((c.fun_pow 2).const_sub 1)
  have e : spinAt n =ᶠ[𝓝 t] (fun x => peak (mid (graph n x))*
      (1-(gain₁ (graph n x)*x)^2)*(1-(gain₂ (graph n x)*x)^2)) := by
    filter_upwards [(tilts_open n).eventually_mem j] with x o
    exact (in_graph o).1.product
  have q : 0 < mid (graph n t) := (abs_nonneg _).trans_lt v.width
  have r : mid (graph n t)<1/3 := by unfold mid; linarith
  have r₁ : 0<1-mid (graph n t) := by linarith
  have r₂ : 0<1-2*mid (graph n t) := by linarith
  have r₃ : 0<1-3*mid (graph n t) := by linarith
  have r₄ : 0<3-4*mid (graph n t) := by linarith
  have hp : 0<peak (mid (graph n t)) := by unfold peak; positivity
  have h₁ : 0<1-graph n t := sub_pos.mpr v.unit
  rw [(f.congr_of_eventuallyEq e).deriv]
  simp only [Function.comp_apply,show (2:ℕ)-1=1 by decide,pow_one,mul_one,
    ← show mid (graph n t)=(1-graph n t)/3 from rfl]
  apply add_neg_of_nonpos_of_neg
  · apply le_of_lt; apply mul_neg_of_neg_of_pos _ z
    apply add_neg_of_nonpos_of_neg
    · apply mul_nonpos_of_nonpos_of_nonneg _ y.le
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by norm_num)
    apply mul_neg_of_pos_of_neg hp
    exact neg_lt_zero.mpr (by positivity)
  apply mul_neg_of_pos_of_neg (mul_pos hp y)
  exact neg_lt_zero.mpr (by positivity)

#print axioms peak_mono
#print axioms spinAt_d
end PC3461.Bifurcation
end
