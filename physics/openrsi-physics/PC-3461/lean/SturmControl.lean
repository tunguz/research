import SturmEnergy

/- An endpoint estimate uniform even as the Kerr inequalities approach
equality. A terminal interval where V≤0 controls the derivative there.
On the remainder of the half-interval use the elementary energy bound. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

structure Control (V : ℝ → ℝ) (a K : ℝ) : Prop where
  cut : a ∈ Ioo (-1:ℝ) 0
  pos : 0<K
  terminal : ∀ x ∈ Ioo (-1) a, V x≤0
  middle : ∀ x ∈ Icc a 0, |1-V x|≤K

variable {V f j : ℝ → ℝ} {a x K : ℝ}

theorem Control.tail (v : Control V a K) (u : Dirichlet V f j) :
    MonotoneOn (fun y => j y^2) (Icc (-1) a) := by
  have t : a<1 := v.cut.2.trans zero_lt_one
  have q : Icc (-1) a ⊆ Global.I := Icc_subset_Icc_right t.le
  have m : Ioo (-1) a ⊆ Global.J := Ioo_subset_Ioo_right t.le
  have l : MonotoneOn (fun y => f y*j y) (Icc (-1) a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun y => j y*j y+f y*(-V y*f y))
      (convex_Icc _ _) ((u.c.mul u.d).mono q) <;> rw [interior_Icc]
    · exact fun y i => ((u.first y (m i)).fun_mul (u.second y (m i))).hasDerivWithinAt
    intro y i
    linarith [mul_nonneg (neg_nonneg.mpr (v.terminal _ i)) (sq_nonneg (f y)),sq_nonneg (j y)]
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun y => -2*V y*(f y*j y))
    (convex_Icc _ _) ((u.d.pow 2).mono q) <;> rw [interior_Icc]
  · intro y i
    exact (((u.second _ (m i)).fun_pow 2).congr_deriv (by ring)).hasDerivWithinAt
  intro y i
  have k := l (left_mem_Icc.mpr v.cut.1.le) (Ioo_subset_Icc_self i) i.1.le
  simp only [u.left,zero_mul] at k
  exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (v.terminal _ i)) k

theorem Control.uniform (v : Control V a K) (u : Dirichlet V f j)
    (i : x ∈ Icc (-1:ℝ) 0) : j x^2≤Real.exp K*size f j 0 := by
  have m : Icc a 0 ⊆ Global.J := fun _ p => ⟨v.cut.1.trans_le p.1,p.2.trans_lt zero_lt_one⟩
  have k := u.toEquation.monotone m v.middle
  have l (y : ℝ) (r : y ∈ Icc a 0) : j y^2≤Real.exp K*size f j 0 := by
    have o := k r (right_mem_Icc.mpr v.cut.2.le) r.2
    simp only [damped,mul_zero,Real.exp_zero,one_mul] at o
    have h : 1≤Real.exp K*Real.exp (K*y) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [v.cut.1,r.1,v.pos]
    have z : j y^2 ≤ size f j y := le_add_of_nonneg_left (sq_nonneg _)
    exact z.trans ((le_mul_of_one_le_left ((sq_nonneg _).trans z) h).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left o (Real.exp_pos _).le))
  rcases le_total a x with e|e
  · exact l _ ⟨e,i.2⟩
  exact (v.tail u ⟨i.1,e⟩ (right_mem_Icc.mpr v.cut.1.le) e).trans
    (l _ (left_mem_Icc.mpr v.cut.2.le))

theorem Control.decay (v : Control V a K) (u : Dirichlet V f j)
    (i : x ∈ Ioo (-1:ℝ) 0) : f x^2≤(1+x)^2*Real.exp K*size f j 0 := by
  obtain ⟨y,p,e⟩ := exists_hasDerivAt_eq_slope f j i.1
    (u.c.mono (Icc_subset_Icc_right (i.2.trans zero_lt_one).le))
    (fun z k => u.first z ⟨k.1,k.2.trans (i.2.trans zero_lt_one)⟩)
  rw [u.left.1,sub_zero,eq_div_iff (sub_ne_zero.mpr i.1.ne')] at e
  rw [← e,mul_pow]
  have l := v.uniform u (show y ∈ Icc (-1:ℝ) 0 from ⟨p.1.le,p.2.le.trans i.2.le⟩)
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg (1+x))]

#print axioms Control.decay
end PC3461.Bifurcation
end
