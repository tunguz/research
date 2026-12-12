import Comparison

/- Radial integration in a complex disk. The regularized average is
holomorphic even at zero and needs no extension across the boundary. -/
open Set Filter Topology Metric
set_option autoImplicit false
noncomputable section
namespace PC3461.AdSAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def avg (f : ℂ → E) (z : ℂ) := ∫ s : ℝ in (0:ℝ)..1, f (s • z)

variable {f g : ℂ → E} {r M : ℝ} {z : ℂ}

private theorem radial_norm {s : ℝ} (hs : s ∈ uIcc (0:ℝ) 1) (z : ℂ) :
    ‖s • z‖ ≤ ‖z‖ := by
  rw [uIcc_of_le zero_le_one] at hs
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg z) hs.2

theorem radial {s : ℝ} (hs : s ∈ uIcc (0:ℝ) 1) (hz : z ∈ closedBall 0 r) :
    s • z ∈ closedBall 0 r :=
  mem_closedBall_zero_iff.mpr ((radial_norm hs z).trans (mem_closedBall_zero_iff.mp hz))

omit [NormedSpace ℂ E] in
private theorem ray (hc : ContinuousOn f (closedBall 0 r)) (hz : z ∈ closedBall 0 r) :
    ContinuousOn (fun s : ℝ => f (s • z)) (uIcc (0:ℝ) 1) :=
  hc.comp (f := fun s : ℝ => s • z) (by fun_prop) (fun _ hs => radial hs hz)

@[simp] theorem avg_zero [CompleteSpace E] (f : ℂ → E) : avg f 0 = f 0 := by
  simp [avg, intervalIntegral.integral_const]

private theorem integral_bound {F : ℝ → E}
    (hb : ∀ s ∈ uIcc (0:ℝ) 1, ‖F s‖ ≤ M) :
    ‖∫ s : ℝ in (0:ℝ)..1, F s‖ ≤ M := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := F) (C := M) (fun t ht => hb t (uIoc_subset_uIcc ht))

theorem bound (_hc : ContinuousOn f (closedBall 0 r))
    (hb : ∀ w ∈ closedBall 0 r, ‖f w‖ ≤ M) (hz : z ∈ closedBall 0 r) :
    ‖avg f z‖ ≤ M :=
  integral_bound (fun _ hs => hb _ (radial hs hz))

theorem delta (hc : ContinuousOn f (closedBall 0 r)) (hc' : ContinuousOn g (closedBall 0 r))
    (hb : ∀ w ∈ closedBall 0 r, ‖f w - g w‖ ≤ M) (hz : z ∈ closedBall 0 r) :
    ‖avg f z - avg g z‖ ≤ M := by
  rw [avg, avg, ← intervalIntegral.integral_sub (ray hc hz).intervalIntegrable
    (ray hc' hz).intervalIntegrable]
  exact integral_bound (fun _ hs => hb _ (radial hs hz))

theorem cont (hc : ContinuousOn f (closedBall 0 r)) :
    ContinuousOn (avg f) (closedBall 0 r) := by
  have hu := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hc
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨δ,hd,step⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos he)
  refine ⟨δ,hd,?_⟩
  intro w hw dist
  rw [dist_eq_norm_sub, avg, avg, ← intervalIntegral.integral_sub
    (ray hc hw).intervalIntegrable (ray hc hz).intervalIntegrable]
  refine lt_of_le_of_lt (integral_bound ?_) (half_lt_self he)
  intro s hs
  rw [← dist_eq_norm_sub]
  apply le_of_lt (step _ (radial hs hw) _ (radial hs hz) ?_)
  rw [dist_eq_norm_sub, ← smul_sub]
  exact (radial_norm hs _).trans_lt (by rwa [← dist_eq_norm_sub])

variable [CompleteSpace E]

/-- The average respects the real structure on Banach-valued functions. -/
theorem real [StarAddMonoid E] [StarModule ℝ E] [ContinuousStar E]
    (hc : ContinuousOn f (closedBall 0 r))
    (hf : ∀ x : ℝ, (x : ℂ) ∈ closedBall 0 r → star (f x) = f x)
    {x : ℝ} (hx : (x : ℂ) ∈ closedBall 0 r) : star (avg f x) = avg f x := by
  let L := (starL' ℝ : E ≃L[ℝ] E).toContinuousLinearMap
  change L (avg f x) = avg f x
  rw [avg, ← L.intervalIntegral_comp_comm (ray hc hx).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro s hs
  change star (f (s • (x : ℂ))) = f (s • (x : ℂ))
  have hr : s • (x : ℂ) = ((s*x : ℝ) : ℂ) := by rw [Complex.real_smul, Complex.ofReal_mul]
  rw [hr]
  exact hf _ (hr ▸ radial hs hx)

/-- An existing holomorphic primitive agrees with the radial line
integral. The real fundamental theorem applies along every radius. -/
private theorem integrate (hc : ContinuousOn f (closedBall 0 r))
    {F : ℂ → E} (hd : ∀ w ∈ ball (0:ℂ) r, HasDerivAt F (f w) w)
    (hz : z ∈ ball 0 r) : z • avg f z = F z - F 0 := by
  have hder : ∀ s ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun t : ℝ => F (t • z)) (z • f (s • z)) s := by
    intro s hs
    have inside := mem_ball_zero_iff.mpr ((radial_norm hs z).trans_lt (mem_ball_zero_iff.mp hz))
    have d : HasDerivAt (fun t : ℝ => t • z) z s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
    exact (hd _ inside).scomp s d
  have hi : ContinuousOn (fun s : ℝ => z • f (s • z)) (uIcc (0:ℝ) 1) :=
    continuousOn_const.smul (ray hc (ball_subset_closedBall hz))
  rw [avg, ← intervalIntegral.integral_smul]
  simpa only [zero_smul, one_smul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi.intervalIntegrable

/-- Radial integration is an antiderivative throughout the open disk. -/
theorem primitive (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r))
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hz : z ∈ ball 0 r) :
    HasDerivAt (fun w => w • avg f w) (f z) z := by
  obtain ⟨F,hF⟩ := hd.isExactOn_ball
  have center := hF 0 (mem_ball_self hr)
  refine ((hF z hz).sub_const (F 0)).congr_of_eventuallyEq ?_
  have near : ∀ᶠ w in 𝓝 z, w ∈ ball (0:ℂ) r := isOpen_ball.mem_nhds hz
  exact near.mono fun _ hw => integrate hc hF hw

/-- Holomorphy at the center follows by identifying the average with
the divided difference of the primitive, including its derivative value. -/
theorem diff (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r))
    (hd : DifferentiableOn ℂ f (ball 0 r)) :
    DifferentiableOn ℂ (avg f) (ball 0 r) := by
  let F := fun w => w • avg f w
  have hF : DifferentiableOn ℂ F (ball 0 r) :=
    fun _ hw => (primitive hr hc hd hw).differentiableAt.differentiableWithinAt
  have zero : (0:ℂ) ∈ ball 0 r := mem_ball_self hr
  apply ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds zero)).mpr hF).congr
  intro w _
  by_cases h : w = 0
  · subst w
    rw [dslope_same, avg_zero]
    exact (primitive hr hc hd zero).deriv.symm
  · rw [dslope_of_ne F h, slope_def_module]
    simp only [F, zero_smul, sub_zero, inv_smul_smul₀ h]

#print axioms radial
#print axioms avg_zero
#print axioms bound
#print axioms delta
#print axioms cont
#print axioms real
#print axioms primitive
#print axioms diff
end PC3461.AdSAverage
end
