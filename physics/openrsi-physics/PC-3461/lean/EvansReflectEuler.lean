import EvansUnscaleEnds
import Mathlib.Analysis.Calculus.LHopital

/-! Regular singular equations with a positive integer weight.
The weighted limit kills the singular solution. The same argument
applies to each successive derivative, increasing the weight by one. -/
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Reflect

theorem right_limit {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Ico 0 1)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf 0 ⟨le_rfl,zero_lt_one⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Ioo_subset_Ico_self))

theorem smooth_step (d : ℕ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Ico 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f (g x) x) (hg : ContDiffOn ℝ d g (Ico 0 1)) :
    ContDiffOn ℝ (d+1:ℕ) f (Ico 0 1) := by
  have h (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : HasDerivWithinAt f (g x) (Ico 0 1) x := by
    rcases hx.1.eq_or_lt with h|h
    · subst x
      have ht : Tendsto (deriv f) (𝓝[>] 0) (𝓝 (g 0)) :=
        (right_limit hg.continuousOn).congr' ((eventually_mem_set.mpr
          (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ hy => (hd _ hy).deriv.symm)
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
        ((hf 0 hx).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT zero_lt_one) ht).mono
        Ico_subset_Ici_self
    exact (hd x ⟨h,hx.2⟩).hasDerivWithinAt
  rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico _ _)]
  exact ⟨fun x hx => (h x hx).differentiableWithinAt,
    fun htop => False.elim ((WithTop.natCast_ne_top d) htop),
    hg.congr (fun x hx => (h x hx).derivWithin (uniqueDiffOn_Ico _ _ x hx))⟩

theorem euler_cont (n : ℕ) (hn : 0 < n) {f g : ℝ → ℝ} (hg : ContinuousOn g (Ico 0 1))
    (h0 : f 0 = g 0 / n) (hl : Tendsto (fun x => x^n * f x) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((g x-n*f x)/x) x) :
    ContinuousOn f (Ico 0 1) := by
  have hb (x : ℝ) (_hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => t^n) ((n:ℝ) * x^(n-1)) x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).pow n)
  have ha (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => t^n * f t) (x^(n-1)*g x) x := by
    have hp := hx.1
    refine ((hb x hx).mul (hd x hx)).congr_deriv ?_
    rw [show x^n = x^(n-1)*x by rw [← pow_succ,Nat.sub_add_cancel hn]]
    field_simp
    ring
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he := HasDerivAt.lhopital_zero_right_on_Ioo zero_lt_one ha hb
    (fun x hx => by have := hx.1; positivity) hl
    (by simpa only [zero_pow hn.ne'] using hz.pow n)
    (show Tendsto _ _ (𝓝 (f 0)) from by
      rw [h0]
      refine ((right_limit hg).div_const (n:ℝ)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : 0 < x := hx
      field_simp)
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · subst x
    refine (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Ico_subset_Ici_self
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_div_cancel_left₀ _ (pow_ne_zero n (show 0 < t from ht).ne')
  exact (hd _ ⟨h,hx.2⟩).continuousAt.continuousWithinAt

theorem euler_regular (d n : ℕ) (hn : 0 < n) {f g : ℝ → ℝ}
    (hg : ContDiffOn ℝ d g (Ico 0 1)) (h0 : f 0 = g 0 / n)
    (hl : Tendsto (fun x => x^n * f x) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((g x-n*f x)/x) x) :
    ContDiffOn ℝ d f (Ico 0 1) := by
  induction d generalizing n f g with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact euler_cont n hn hg.continuousOn h0 hl hd
  | succ d ih =>
    have hc := euler_cont n hn hg.continuousOn h0 hl hd
    rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico _ _)] at hg
    let v := derivWithin g (Ico 0 1)
    let u (x : ℝ) := if x = 0 then v 0 / ((n+1:ℕ):ℝ) else (g x-n*f x)/x
    have hu (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : u x = (g x-n*f x)/x :=
      ite_eq_right hx.1.ne'
    refine smooth_step d hc (g := u) (fun x hx => by rw [hu x hx]; exact hd x hx)
      (ih (n+1) (by omega) (g := v) hg.2.2 (ite_eq_left rfl) ?_ ?_)
    · have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      have ht' := (hz.pow n).mul ((right_limit hg.1.continuousOn).sub
        ((right_limit hc).const_mul (n:ℝ)))
      rw [zero_pow hn.ne',zero_mul] at ht'
      refine ht'.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hp := hx.1
      rw [hu x hx,pow_succ]
      field_simp
    · intro x hx
      have hp := hx.1
      have hG : HasDerivAt g (v x) x :=
        (hg.1 x (Ioo_subset_Ico_self hx)).hasDerivWithinAt.hasDerivAt (Ico_mem_nhds hp hx.2)
      refine (((hG.sub ((hd x hx).const_mul (n:ℝ))).div (hasDerivAt_id' x) hp.ne').congr_deriv
        ?_).congr_of_eventuallyEq ?_
      · rw [hu x hx]
        simp only [Pi.sub_apply]
        push_cast
        field_simp
        ring
      filter_upwards [Ioo_mem_nhds hp hx.2] with t ht
      exact hu t ht

#print axioms euler_regular
end PC3461.Evans.Reflect
