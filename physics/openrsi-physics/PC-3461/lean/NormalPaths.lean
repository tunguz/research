import NormalMetric

/- Superposition on continuous paths. Smooth dependence of the
path-valued map follows from uniform differentiation on the
compact parameter space. No global boundedness of the field is
required outside its smooth domain. -/
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
namespace PC3461.Geodesic

variable {I E F : Type*} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem uniform {X : Type*} [TopologicalSpace X] {f : X} {P : X → I → Prop}
    (h : ∀ t, ∀ᶠ z in 𝓝 (f,t), P z.1 z.2) : ∀ᶠ g in 𝓝 f, ∀ t, P g t := by
  let U : Set (X × I) := {z | P z.1 z.2}
  have j : ({f} : Set X) ×ˢ univ ⊆ interior U := by
    rintro ⟨x,t⟩ ⟨e,_⟩
    change x=f at e
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨A,B,a,_,fa,hb,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior j
  filter_upwards [a.eventually_mem (fa (mem_singleton _))] with g hg t
  exact (show (g,t) ∈ U from interior_subset (sub ⟨hg,hb trivial⟩))

def applyPath (b : C(I,E →L[ℝ] F)) : C(I,E) →ₗ[ℝ] C(I,F) where
  toFun f := ⟨fun t => b t (f t),b.continuous.clm_apply f.continuous⟩
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem applyPath_le (b : C(I,E →L[ℝ] F)) (f : C(I,E)) :
    ‖applyPath b f‖ ≤ ‖b‖*‖f‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  exact ((b t).le_opNorm (f t)).trans
    (mul_le_mul (b.norm_coe_le_norm t) (f.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg b))

def applyPathL : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let A : C(I,E →L[ℝ] F) →ₗ[ℝ] C(I,E) →L[ℝ] C(I,F) :=
    { toFun := fun b => (applyPath b).mkContinuous ‖b‖ (applyPath_le b)
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  have h (b : C(I,E →L[ℝ] F)) : ‖A b‖ ≤ 1 * ‖b‖ := by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound (A b) (norm_nonneg b) (applyPath_le b)
  exact LinearMap.mkContinuous (E:=C(I,E →L[ℝ] F)) (F:=C(I,E) →L[ℝ] C(I,F)) (σ:=RingHom.id ℝ) A 1 h

theorem applyPathL_eq (b : C(I,E →L[ℝ] F)) (f : C(I,E)) (t : I) :
    applyPathL b f t=b t (f t) := rfl

def paths (U : Set E) := {f : C(I,E) | ∀ t, f t ∈ U}

omit [NormedSpace ℝ E] in
theorem paths_open {U : Set E} (o : IsOpen U) : IsOpen (paths (I:=I) U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  exact uniform (f:=f) (P:=fun g t => g t ∈ U)
    (fun t => continuous_eval.continuousAt.eventually (o.eventually_mem (hf t)))

open Classical in
def post (A : E → F) (f : C(I,E)) : C(I,F) :=
  if h : Continuous (A ∘ f) then ⟨_,h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompactSpace I] in
theorem post_eq {U : Set E} {A : E → F} (c : ContinuousOn A U)
    {f : C(I,E)} (hf : f ∈ paths U) (t : I) : post A f t=A (f t) := by
  have h := c.comp_continuous f.continuous (fun t => hf t)
  simp [post,h]

theorem local_estimate {U : Set E} (o : IsOpen U) {A : E → F} (c : ContDiffOn ℝ ∞ A U)
    {f : C(I,E)} (hf : f ∈ paths U) {ε : ℝ} (he : 0<ε) (t : I) :
    ∀ᶠ z in 𝓝 (f,t), ‖A (z.1 z.2)-A (f z.2)-fderiv ℝ A (f z.2) (z.1 z.2-f z.2)‖ ≤
      ε*‖z.1 z.2-f z.2‖ := by
  have h := c.contDiffAt (o.mem_nhds (hf t))
  have g := (h.hasStrictFDerivAt (by simp)).isLittleO.bound (show 0<ε/2 by positivity)
  have b : ContinuousAt (fun z : C(I,E) × I => f z.2) (f,t) :=
    (f.continuous.comp continuous_snd).continuousAt
  have e : ContinuousAt (fun z : C(I,E) × I => (z.1 z.2,f z.2)) (f,t) :=
    continuous_eval.continuousAt.prodMk_nhds b
  have d : ContinuousAt (fun z : C(I,E) × I => fderiv ℝ A (f z.2)) (f,t) :=
    (h.continuousAt_fderiv (by simp)).comp (x:=(f,t)) (f:=fun z : C(I,E) × I => f z.2) b
  have l : ∀ᶠ z in 𝓝 (f,t), ‖fderiv ℝ A (f t)-fderiv ℝ A (f z.2)‖ < ε/2 :=
    (continuousAt_const.sub d).norm.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [e.eventually g,l] with z hz hx
  let v := z.1 z.2-f z.2
  change ‖A (z.1 z.2)-A (f z.2)-fderiv ℝ A (f t) v‖ ≤ ε/2*‖v‖ at hz
  let m := fderiv ℝ A (f t)-fderiv ℝ A (f z.2)
  have n : ‖m v‖ ≤ ε/2*‖v‖ :=
    (m.le_opNorm v).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
  calc
    _ = ‖(A (z.1 z.2)-A (f z.2)-fderiv ℝ A (f t) v)+m v‖ := by
      congr 1
      change _-fderiv ℝ A (f z.2) v=_
      rw [show m v=fderiv ℝ A (f t) v-fderiv ℝ A (f z.2) v from rfl]
      abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hz n).trans (by change _ ≤ ε*‖v‖; linarith))

#print axioms uniform
#print axioms applyPathL_eq
#print axioms paths_open
#print axioms local_estimate
end PC3461.Geodesic
end
