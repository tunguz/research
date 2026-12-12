import SturmUniform
import SturmParity

/- Uniform separation of successive eigenparameters, proved by the
mean value theorem for the mixed Wronskian on the left half. No
boundary extension of the nonlinear shooting chart is needed. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b c r R a x K : ℝ} {f j g k : ℝ → ℝ}

def bound (R K : ℝ) := 2/(1-R)*Real.exp K

theorem weighted_control (q : R<1) (p : r ∈ Icc 0 R) (i : x ∈ Ioo (-1:ℝ) 0)
    (v : Control (potential b r) a K) (u : Dirichlet (potential b r) f j) :
    plus r x*f x^2≤bound R K*size f j 0 := by
  have o := plus_pos p.1 (p.2.trans_lt q) (show x ∈ Global.J from ⟨i.1,i.2.trans zero_lt_one⟩)
  have n : 0 ≤ size f j 0 := by unfold size; positivity
  refine (mul_le_mul_of_nonneg_left (v.decay u i) o.le).trans ?_
  unfold bound
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (plus_control q p i) (Real.exp_pos K).le) n

theorem middle_value (v : Dirichlet (potential b r) f j)
    (w : Dirichlet (potential c r) g k) :
    ∃ x ∈ Ioo (-1:ℝ) 0, cross f j g k 0=(shift b-shift c)*plus r x*f x*g x := by
  have l : Icc (-1:ℝ) 0 ⊆ Global.I := Icc_subset_Icc_right zero_le_one
  obtain ⟨y,i,e⟩ := exists_hasDerivAt_eq_slope _ (fun y => (shift b-shift c)*plus r y*f y*g y)
    (by norm_num : (-1:ℝ)<0) ((v.toEquation.cross_c w.toEquation).mono l)
    (by
      intro y h
      refine (v.toEquation.cross_d w.toEquation
        (show y ∈ Global.J from ⟨h.1,h.2.trans zero_lt_one⟩)).congr_deriv ?_
      unfold potential
      ring)
  exact ⟨y,i,by simpa [cross,v.left] using e.symm⟩

theorem separation (q : R<1) (p : r ∈ Icc 0 R) (v : Dirichlet (potential b r) f j)
    (w : Dirichlet (potential c r) g k)
    (z : (nodes g).ncard=(nodes f).ncard+1)
    (o : Control (potential b r) a K) (h : Control (potential c r) a K) :
    1≤(shift b-shift c)^2*bound R K^2 := by
  have i₀ : (0:ℝ) ∈ Global.J := by unfold Global.J; norm_num
  have i := p.2.trans_lt q
  have y := central_det v w (continuous_potential i b) (continuous_potential i c)
    (potential_even b r) (potential_even c r) z
  obtain ⟨t,s,l⟩ := middle_value v w
  have a' := v.size_pos (continuous_potential i b) i₀
  have b' := w.size_pos (continuous_potential i c) i₀
  have c' := plus_pos p.1 i (show t ∈ Global.J from ⟨s.1,s.2.trans zero_lt_one⟩)
  have d : 0<bound R K := mul_pos (div_pos (by norm_num) (sub_pos.mpr q)) (Real.exp_pos _)
  have r' := mul_le_mul_of_nonneg_left
    (mul_le_mul (weighted_control q p s o v) (weighted_control q p s h w)
      (by positivity) (by positivity)) (sq_nonneg (shift b-shift c))
  apply le_of_mul_le_mul_right _ (mul_pos a' b')
  conv_lhs => rw [one_mul,← y,l]
  linarith only [r']

theorem uniform_gap (p : 0≤R) (q : R<1) :
    ∃ T : ℝ, ∀ (n : ℕ) (t b c : ℝ), t^2≤R → b ∈ Icc (1/5:ℝ) 1 → c ∈ Icc (1/5:ℝ) 1 →
      Resonance b t n → Resonance c t (n+1) → 1≤(shift b-shift c)^2*T := by
  obtain ⟨_,K,l⟩ := uniform_control p q
  refine ⟨bound R K^2,?_⟩
  intro n t b c e i j u v
  obtain ⟨h,x,z,g⟩ := u
  obtain ⟨m,y,o,w⟩ := v
  obtain ⟨d,r⟩ := choice h.small
  obtain ⟨_,_,s,nf⟩ := symmetrize h z g r
  obtain ⟨_,_,a,ng⟩ := symmetrize m o w r
  have δ : d^2 ∈ Icc 0 R := ⟨sq_nonneg d,r.sq_le.trans e⟩
  exact separation q δ s a (by rw [nf,ng]) (l _ i _ δ) (l _ j _ δ)

#print axioms separation
#print axioms uniform_gap
end PC3461.Bifurcation
end
