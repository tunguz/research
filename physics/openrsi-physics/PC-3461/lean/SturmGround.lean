import SturmConnected

/- Sharp universal lower barrier for E=10/(3b). The critical
comparison profile √(1−x²) has an infinite derivative at the ends.
Replace it by √(1−a x²) with a chosen strictly below one, preserving
strict comparison on the whole interval and regular boundary traces. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def test (a x : ℝ) := Real.sqrt (1-a*x^2)
def testV (a x : ℝ) := a/(1-a*x^2)^2

variable {r a b t x : ℝ} {n : ℕ}

theorem test_pos (p : 0≤a) (q : a<1) (i : x ∈ Global.I) : 0<1-a*x^2 := by
  have o : x^2≤1 := by nlinarith [i.1,i.2]
  exact sub_pos.mpr ((mul_le_of_le_one_right p o).trans_lt q)

theorem test_equation (p : 0≤a) (q : a<1) :
    Equation (testV a) (test a) (fun x => -a*x/test a x) := by
  have d (y : ℝ) (i : y ∈ Global.I) :
      HasDerivAt (test a) (-a*y/test a y) y := by
    have l := test_pos p q i
    refine (((((hasDerivAt_id' y).fun_pow 2).const_mul a).const_sub 1).sqrt l.ne').congr_deriv ?_
    unfold test
    ring
  have c : ContinuousOn (test a) Global.I := fun y i => (d y i).continuousAt.continuousWithinAt
  have w (y : ℝ) (i : y ∈ Global.I) : 0<test a y := Real.sqrt_pos_of_pos (test_pos p q i)
  refine ⟨c,(show ContinuousOn (fun x => -a*x) Global.I by fun_prop).div c
    (fun y i => (w y i).ne'),fun y i => d y (Ioo_subset_Icc_self i),?_⟩
  intro y i
  have k : y ∈ Global.I := Ioo_subset_Icc_self i
  refine (((hasDerivAt_id' y).const_mul (-a)).fun_div (d y k) (w y k).ne').congr_deriv ?_
  have s : test a y ^ 2=1-a*y^2 := Real.sq_sqrt (test_pos p q k).le
  rw [testV,← s]
  field_simp [(w y k).ne']
  nlinarith

theorem ground_le (p : 0≤r) (q : r<1) (h : shift b≤1/2) (i : x ∈ Global.J) :
    potential b r x ≤ testV ((1+r)/2) x := by
  let a := (1+r)/2
  have l : 0≤a := by unfold a; linarith
  have m : a<1 := by unfold a; linarith
  have g := test_pos l m (Ioo_subset_Icc_self i)
  have d := divisor_pos q i
  have o : (1-a*x^2)^2-divisor r x=((1-r)*x^2)^2/4 := by unfold a divisor; ring
  have v : divisor r x ≤ (1-a*x^2)^2 := sub_nonneg.mp (o.trans_ge (by positivity))
  have k := mul_le_mul_of_nonneg_right h (plus_pos p q i).le
  refine le_trans (sub_le_sub k (le_refl _)) ?_
  change 1/2*plus r x-8*x^2*minus r x^2≤testV a x
  rw [show 1/2*plus r x=a/divisor r x by unfold plus a; ring,testV,minus]
  have e : a*x^2*divisor r x ≤ 32*(1-a*x^2)^2 := by
    have y := mul_le_of_le_one_right l (interior_sq i).le
    exact (mul_le_of_le_one_left d.le (y.trans m.le)).trans
      (v.trans (by nlinarith [sq_nonneg (1-a*x^2)]))
  have s := mul_le_mul_of_nonneg_left e (show 0≤x^2*(1-r)^2 by positivity)
  field_simp [d.ne',g.ne']
  linarith [congrArg (a*divisor r x*·) o]

theorem ground_strict (p : 0≤r) (q : r<1) (h : shift b≤1/2) (i : x ∈ Global.J) :
    potential b r x < testV ((3+r)/4) x := by
  have a := test_pos (show 0≤(3+r)/4 by linarith) (by linarith) (Ioo_subset_Icc_self i)
  have u : (1+r)/2<(3+r)/4 := by linarith
  refine (ground_le p q h i).trans_lt ?_
  unfold testV
  have c : 1-(3+r)/4*x^2≤1-(1+r)/2*x^2 := by nlinarith [mul_nonneg (sub_pos.mpr u).le (sq_nonneg x)]
  exact div_lt_div₀ u (pow_le_pow_left₀ a.le c 2) (by linarith) (by positivity)

theorem Resonance.sharp (h : Resonance b t n) : b<4/7 := by
  obtain ⟨l,u,v,w⟩ := h
  obtain ⟨d,z⟩ := choice l.small
  obtain ⟨f,j,k,_⟩ := symmetrize l v w z
  by_contra! e
  have m : shift b≤1/2 := by
    rw [shift,sub_le_iff_le_add,div_le_iff₀ (by linarith [l.pos])]
    linarith
  let a := (3+d^2)/4
  have p : 0≤a := by unfold a; positivity
  have q : a<1 := by unfold a; linarith [z.sq]
  have g : nodes (test a)=∅ := eq_empty_iff_forall_notMem.mpr fun x i =>
    (Real.sqrt_pos_of_pos (test_pos p q (Ioo_subset_Icc_self i.1))).ne' i.2
  have r := k.compare (test_equation p q)
    (fun _ i => ground_strict (sq_nonneg d) z.sq m i) (by rw [g]; exact finite_empty)
  simp [g] at r

#print axioms Resonance.sharp
end PC3461.Bifurcation
end
