import SturmUpper

/- Near a double-root limit use x=1−exp(−2s) on the right half.
The rescaled solution oscillates at least once per interval of
length π if the original potential exceeds 1/(2(1−x)²). -/
open Set Metric Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000
noncomputable section
namespace PC3461.Bifurcation
open AdSResponse AdSSection Match Negative
attribute [local fun_prop] analyticAt_fst analyticAt_snd AnalyticAt.prod

def logX (s : ℝ) := 1-Real.exp (-2*s)
def logF (f : ℝ → ℝ) (s : ℝ) := Real.exp s*f (logX s)
def logJ (f j : ℝ → ℝ) (s : ℝ) := logF f s+2*Real.exp s*(1-logX s)*j (logX s)
def logV (V : ℝ → ℝ) (s : ℝ) := 4*(1-logX s)^2*V (logX s)-1

variable {V f j : ℝ → ℝ} {s a : ℝ}

theorem logX_d (s : ℝ) : HasDerivAt logX (2*(1-logX s)) s := by
  refine ((((hasDerivAt_id' s).const_mul (-2)).exp).const_sub 1).congr_deriv ?_
  unfold logX
  ring

theorem logX_strict : StrictMono logX := by
  intro x y h
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith : -2*y< -2*x)) _

theorem logX_pos (p : 0 ≤ s) : 0≤logX s :=
  (show logX 0=0 by simp [logX]).symm.le.trans (logX_strict.monotone p)

theorem logX_mem (p : 0 ≤ s) : logX s ∈ Global.J :=
  ⟨lt_of_lt_of_le (by norm_num) (logX_pos p),sub_lt_self _ (Real.exp_pos _)⟩

theorem Equation.log_first (r : Equation V f j) (p : 0 ≤ s) :
    HasDerivAt (logF f) (logJ f j s) s := by
  refine ((Real.hasDerivAt_exp s).fun_mul ((r.first _ (logX_mem p)).comp s
    (logX_d s))).congr_deriv ?_
  simp only [Function.comp_apply,logJ,logF]
  ring

theorem Equation.log_second (r : Equation V f j) (p : 0 ≤ s) :
    HasDerivAt (logJ f j) (-logV V s * logF f s) s := by
  have d := ((Real.hasDerivAt_exp s).const_mul 2).fun_mul ((logX_d s).const_sub 1)
  refine ((r.log_first p).fun_add (d.fun_mul ((r.second _ (logX_mem p)).comp s
    (logX_d s)))).congr_deriv ?_
  simp only [Function.comp_apply,logJ,logF,logV]
  ring

theorem Equation.oscillate (r : Equation V f j) (p : 0≤a)
    (u : ∀ s ∈ Ioo a (a+Real.pi), 1 < logV V s) :
    ∃ s ∈ Ioo a (a+Real.pi), f (logX s)=0 := by
  by_contra! e
  have h := lt_add_of_pos_right a Real.pi_pos
  have c : ContinuousOn (logF f) (Icc a (a+Real.pi)) :=
    fun _ i => (r.log_first (p.trans i.1)).continuousAt.continuousWithinAt
  obtain ⟨q,v⟩ := orient h (c.mono Ioo_subset_Icc_self)
    (fun s i => mul_ne_zero (Real.exp_pos _).ne' (e s i))
  let H := fun s => q*(Real.cos (s-a)*logF f s - Real.sin (s-a)*logJ f j s)
  have d (s : ℝ) (l : 0 ≤ s) :
      HasDerivAt H ((logV V s-1)*Real.sin (s-a)*(q*logF f s)) s := by
    have g := (hasDerivAt_id' s).sub_const a
    refine (((g.cos.fun_mul (r.log_first l)).fun_sub
      (g.sin.fun_mul (r.log_second l))).const_mul q).congr_deriv ?_
    ring
  have m : StrictMonoOn H (Icc a (a+Real.pi)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ i => (d _ (p.trans i.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s i
    rw [(d _ (p.trans i.1.le)).deriv]
    exact mul_pos (mul_pos (sub_pos.mpr (u _ i))
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr i.1) (by linarith [i.2]))) (v _ i)
  have o (b : ℝ) (i : 0≤b) : ContinuousAt (fun s => q*logF f s) b :=
    continuousAt_const.mul (r.log_first i).continuousAt
  have l : 0≤q*logF f a := ge_of_tendsto
    ((o _ p).tendsto.mono_left (show 𝓝[>] a ≤ 𝓝 a from nhdsWithin_le_nhds))
    (by filter_upwards [Ioo_mem_nhdsGT h] with s i; exact (v s i).le)
  have k : 0≤q*logF f (a+Real.pi) := ge_of_tendsto
    ((o _ (p.trans h.le)).tendsto.mono_left
      (show 𝓝[<] (a+Real.pi) ≤ 𝓝 (a+Real.pi) from nhdsWithin_le_nhds))
    (by filter_upwards [Ioo_mem_nhdsLT h] with s i; exact (v s i).le)
  have y := m (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  simp [H] at y
  linarith

#print axioms Equation.oscillate
end PC3461.Bifurcation
end
