import SturmFinite

/- Energy control on compact subintervals and the absence of double
zeros. The proof uses only the differential equation in the open
interval and the finiteness of the nodal set. -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def size (f j : ℝ → ℝ) (x : ℝ) := f x^2+j x^2
def damped (f j : ℝ → ℝ) (K x : ℝ) := Real.exp (K*x)*size f j x

variable {V f j : ℝ → ℝ} {a b x K : ℝ}

theorem Equation.size_d (u : Equation V f j) (i : x ∈ Global.J) :
    HasDerivAt (size f j) (2*(1-V x)*f x*j x) x := by
  refine (((u.first _ i).fun_pow 2).fun_add ((u.second _ i).fun_pow 2)).congr_deriv ?_
  ring

theorem Equation.damped_d (u : Equation V f j) (i : x ∈ Global.J) (K : ℝ) :
    HasDerivAt (damped f j K)
      (Real.exp (K*x)*(K*size f j x+2*(1-V x)*f x*j x)) x := by
  refine ((((hasDerivAt_id' x).const_mul K).exp).fun_mul (u.size_d i)).congr_deriv ?_
  ring

theorem Equation.monotone (u : Equation V f j) (ab : Icc a b ⊆ Global.J)
    (q : ∀ x ∈ Icc a b, |1-V x|≤K) : MonotoneOn (damped f j K) (Icc a b) := by
  have h := fun x i => (u.damped_d (ab (show x ∈ Icc a b from i)) K)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ i => (h _ i).continuousAt.continuousWithinAt) <;> rw [interior_Icc]
  · exact fun _ i => (h _ (Ioo_subset_Icc_self i)).differentiableAt.differentiableWithinAt
  intro y i
  rw [(h _ (Ioo_subset_Icc_self i)).deriv]
  apply mul_nonneg (Real.exp_pos _).le
  obtain ⟨l,r⟩ := abs_le.mp (q _ (Ioo_subset_Icc_self i))
  unfold size
  linarith [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (f y+j y)),
    mul_nonneg (sub_nonneg.mpr r) (sq_nonneg (f y-j y))]

theorem Dirichlet.size_pos (u : Dirichlet V f j) (c : ContinuousOn V Global.J)
    (i : x ∈ Global.J) : 0<size f j x := by
  obtain ⟨a,l,r⟩ := exists_between i.1
  have t : Icc a x ⊆ Global.J :=
    fun _ k => ⟨l.trans_le k.1,k.2.trans_lt i.2⟩
  obtain ⟨M,q⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c:=(1:ℝ))).sub (c.mono t))
  have w := u.toEquation.monotone t (K:=M) fun y s => by simpa using q y s
  by_contra! e
  apply (Set.Ioo_infinite r) (u.fin.subset (show Ioo a x ⊆ nodes f from ?_))
  intro y k
  have l' := w (Ioo_subset_Icc_self k) (right_mem_Icc.mpr r.le) k.2.le
  have p := nonpos_of_mul_nonpos_right
    (l'.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le e)) (Real.exp_pos _)
  exact ⟨t (Ioo_subset_Icc_self k),by unfold size at p; nlinarith [sq_nonneg (j y)]⟩

theorem continuous_potential {r : ℝ} (p : r<1) (b : ℝ) :
    ContinuousOn (potential b r) Global.J := by
  have d : ContinuousOn (divisor r) Global.J := by unfold divisor; fun_prop
  have q : ∀ y ∈ Global.J, divisor r y≠0 := fun _ i => (divisor_pos p i).ne'
  unfold potential plus minus
  fun_prop (disch := exact q)

#print axioms Equation.monotone
#print axioms Dirichlet.size_pos
end PC3461.Bifurcation
end
