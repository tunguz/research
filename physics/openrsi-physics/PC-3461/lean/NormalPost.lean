import NormalPaths

/- Smooth dependence on paths, including all derivatives. -/
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Geodesic
universe u
variable {I : Type*} {E F : Type u} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set E} {A : E → F} {f : C(I,E)}

theorem post_D (o : IsOpen U) (c : ContDiffOn ℝ ∞ A U) (hf : f ∈ paths U) :
    HasFDerivAt (post A) (applyPathL (post (fderiv ℝ A) f)) f := by
  have m := (contDiffOn_infty_iff_fderiv_of_isOpen o).mp c
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro ε he
  have k := uniform (P:=fun g t => ‖A (g t)-A (f t)-fderiv ℝ A (f t) (g t-f t)‖ ≤
    ε*‖g t-f t‖) (f:=f) (local_estimate o c hf he)
  filter_upwards [k,(paths_open o).eventually_mem hf] with g hg hu
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg (g-f)))).mpr
  intro t
  simp only [ContinuousMap.sub_apply,applyPathL_eq,post_eq c.continuousOn hu,
    post_eq c.continuousOn hf,post_eq m.2.continuousOn hf]
  exact (hg t).trans (mul_le_mul_of_nonneg_left ((g-f).norm_coe_le_norm _) he.le)

theorem post_smooth (o : IsOpen U) (c : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (post (I:=I) A) (paths U) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hf => (post_D o c hf).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (paths_open o)]
    refine ⟨fun _ hf => (post_D o c hf).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have j := ih ((contDiffOn_infty_iff_fderiv_of_isOpen o).mp c).2
    have b : ContDiff ℝ n (applyPathL (I:=I) (E:=E) (F:=F)) := by
      exact ContinuousLinearMap.contDiff _
    have k := b.comp_contDiffOn j
    exact k.congr (fun _ hf => (post_D o c hf).fderiv)

theorem post_smoothAt (o : IsOpen U) (c : ContDiffOn ℝ ∞ A U) (hf : f ∈ paths U) :
    ContDiffAt ℝ ∞ (post A) f :=
  (post_smooth o c).contDiffAt ((paths_open o).mem_nhds hf)

#print axioms post_D
#print axioms post_smooth
#print axioms post_smoothAt
end PC3461.Geodesic
end
