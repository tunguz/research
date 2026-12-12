import SturmControl

/- Uniformity of the energy estimate for all b≥1/5 and d² in a
fixed compact subset of [0,1). -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

variable {b c r R x : ℝ}

theorem uniform_control (p : 0≤R) (q : R<1) :
    ∃ a K : ℝ, ∀ b ∈ Icc (1/5:ℝ) 1, ∀ r ∈ Icc 0 R, Control (potential b r) a K := by
  let δ := (1-R)^2/64
  let a := -1+δ
  have d : 0<δ := by unfold δ; have := sub_pos.mpr q; positivity
  have l : δ≤1/64 := by unfold δ; nlinarith
  have h : a ∈ Ioo (-1:ℝ) 0 := by unfold a; constructor <;> linarith
  let S := Icc (1/5:ℝ) 1 ×ˢ Icc 0 R ×ˢ Icc a 0
  let F := fun z : Triple => 1-potential z.1 z.2.1 z.2.2
  have m (z : Triple) (i : z ∈ S) : divisor z.2.1 z.2.2≠0 :=
    (divisor_pos (i.2.1.2.trans_lt q) ⟨h.1.trans_le i.2.2.1,i.2.2.2.trans_lt zero_lt_one⟩).ne'
  have w (z : Triple) (i : z ∈ S) : 3*z.1≠0 := by linarith [i.1.1]
  have f : ContinuousOn F S := by
    unfold F potential plus minus shift
    have y : ContinuousOn (fun z : Triple => divisor z.2.1 z.2.2) S := by unfold divisor; fun_prop
    fun_prop (disch := first | exact m | exact w)
  obtain ⟨K,k⟩ := (show IsCompact S from isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    ).exists_bound_of_continuousOn f
  refine ⟨a,max K 1,?_⟩
  intro b i r j
  refine ⟨h,zero_lt_one.trans_le (le_max_right _ _),?_,?_⟩
  · intro x o
    have x' : x ∈ Global.J := ⟨o.1,o.2.trans (h.2.trans zero_lt_one)⟩
    have z := divisor_pos (j.2.trans_lt q) x'
    have e : 1-x^2≤2*δ := by unfold a at o; nlinarith [o.2,sq_nonneg (1+x)]
    have y : 1/2≤x^2 := by linarith
    have v : divisor r x≤2*δ := by
      unfold divisor
      exact (mul_le_of_le_one_right (sub_pos.mpr (interior_sq x')).le
        (sub_le_self _ (mul_nonneg j.1 (sq_nonneg _)))).trans e
    have o' : 64*δ≤(1-r)^2 := by
      unfold δ
      linarith [pow_le_pow_left₀ (sub_pos.mpr q).le (sub_le_sub_left j.2 1) 2]
    have u : shift b≤16 := by
      rw [shift,sub_le_iff_le_add,div_le_iff₀ (by linarith [i.1])]
      linarith [i.1]
    have s := mul_le_mul_of_nonneg_right
      (show shift b*(1+r)≤32 by nlinarith [j.1,j.2]) z.le
    unfold potential plus minus
    field_simp [z.ne']
    linarith [mul_le_mul_of_nonneg_right y (sq_nonneg (1-r))]
  intro x o
  have := k (b,r,x) ⟨i,j,o⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem plus_control (q : R<1) (j : r ∈ Icc 0 R) (i : x ∈ Ioo (-1:ℝ) 0) :
    plus r x*(1+x)^2≤2/(1-R) := by
  have w : x ∈ Global.J := ⟨i.1,i.2.trans zero_lt_one⟩
  have z := divisor_pos (j.2.trans_lt q) w
  have l : 1-R≤1-r*x^2 := by nlinarith [j.1,j.2,interior_sq w]
  have u : (1+x)^2≤1-x^2 := by nlinarith [i.1,i.2]
  have e : (1+x)^2*(1-R)≤divisor r x :=
    mul_le_mul u l (sub_pos.mpr q).le (sub_pos.mpr (interior_sq w)).le
  rw [plus,div_mul_eq_mul_div,div_le_div_iff₀ z (sub_pos.mpr q)]
  linarith [mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith [j.2])
    (mul_nonneg (sq_nonneg (1+x)) (sub_pos.mpr q).le)]

#print axioms uniform_control
#print axioms plus_control
end PC3461.Bifurcation
end
