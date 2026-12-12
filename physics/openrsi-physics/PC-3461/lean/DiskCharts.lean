import DiskCoordinates

/- The disk coordinates give actual charts. Smoothness is proved in
the ambient real vector space in each direction, hence includes the
coordinate changes on all chart overlaps. -/
open Set Filter Topology
open scoped Real ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace PC3461.Disk
open Global

variable {s φ : ℝ} {z : S3} {p : Coord}
theorem inverse (h : z ∈ range s φ) :
    unpack s φ z.val ∈ domain ∧ embed s φ (unpack s φ z.val) = z := by
  let v := swap s z.val
  let w := v.2 * cis (-φ)
  have hw : w ∈ Complex.slitPlane := h
  obtain ⟨ha,hn⟩ := Complex.mem_slitPlane_iff_arg.mp hw
  have hj : ‖w‖ = ‖v.2‖ := by simp [w,cis_norm]
  have j : ‖v.1‖^2 + ‖v.2‖^2 = 1 := (sphere_swap s _).mpr z.property
  have ht : t (pol v.1)/2 = ‖v.1‖^2 := by
    rw [← transverse_sq,transverse_pol]
  have h2 : t (pol v.1) < 2 := by
    have := sq_pos_of_pos (norm_pos_iff.mpr hn)
    rw [hj] at this
    linarith
  have sz : size (pol v.1) = ‖w‖ := by
    rw [hj,size,show (2-t (pol v.1))/2 = ‖v.2‖^2 by linarith,Real.sqrt_sq (norm_nonneg _)]
  have e : (size (pol v.1):ℂ)*cis (φ+w.arg) = v.2 := by
    rw [sz,add_comm,cis_add,← mul_assoc]
    have w' : (‖w‖:ℂ)*cis w.arg = w := Complex.norm_mul_exp_arg_mul_I _
    rw [w']
    unfold w
    rw [mul_assoc,← cis_add,neg_add_cancel,cis_zero,mul_one]
  change (pol v.1,w.arg) ∈ domain ∧ embed s φ (pol v.1,w.arg) = z
  refine ⟨⟨h2,Complex.neg_pi_lt_arg _,lt_of_le_of_ne (Complex.arg_le_pi w) ha⟩,?_⟩
  apply Subtype.ext
  rw [embed_val _ _ h2.le,build]
  simp only [transverse_pol,e,Prod.mk.eta]
  exact swap_twice _ _

theorem swap_smooth (s : ℝ) : ContDiff ℝ ∞ (swap s) := by
  unfold swap
  by_cases b : s=1
  · simp only [b,ite_true]; fun_prop
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false b)]
    change ContDiff ℝ ∞ (fun z : ℂ × ℂ => (z.2,z.1))
    fun_prop

theorem arg_smooth {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have h : ContDiffAt ℝ ∞ Complex.log w := (Complex.contDiffAt_log hw).restrict_scalars ℝ
  have e : Complex.arg = Complex.imCLM ∘ Complex.log := by ext; simp [Complex.log_im]
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp _ h

theorem smooth_build (s φ : ℝ) (h : t p.1 < 2) : ContDiffAt ℝ ∞ (build s φ) p := by
  have e : ContDiffAt ℝ ∞ (fun z : Coord => size z.1) p := by
    unfold size
    exact ContDiffAt.sqrt (by unfold t; fun_prop) (by linarith)
  apply (swap_smooth s).contDiffAt.comp (f := fun q : Coord =>
    (transverse q.1, (size q.1:ℂ) * cis (φ+q.2)))
  unfold transverse cart cis
  change ContDiffAt ℝ ∞ (fun q : Coord => ((Complex.ofRealCLM q.1.1 +
    Complex.ofRealCLM q.1.2 * Complex.I)/Complex.ofRealCLM (Real.sqrt 2),
    Complex.ofRealCLM (size q.1) * Complex.exp (Complex.ofRealCLM (φ+q.2)*Complex.I))) p
  fun_prop

theorem smooth_unpack {v : ℂ × ℂ} (h : (swap s v).2*cis (-φ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (unpack s φ) v := by
  have b := swap_smooth s
  have d := (arg_smooth h).comp (f := fun w => (swap s w).2*cis (-φ)) v (by fun_prop)
  apply ContDiffAt.prodMk _ d
  change ContDiffAt ℝ ∞ (fun w => (Complex.reCLM ((Real.sqrt 2:ℂ)*(swap s w).1),
    Complex.imCLM ((Real.sqrt 2:ℂ)*(swap s w).1))) v
  fun_prop

def chart (s φ : ℝ) : OpenPartialHomeomorph Coord S3 where
  toFun := embed s φ
  invFun z := unpack s φ z.val
  source := domain
  target := range s φ
  map_source' _ h := (recover s φ h).2
  map_target' _ h := (inverse h).1
  left_inv' p h := by rw [embed_val _ _ h.1.le]; exact (recover s φ h).1
  right_inv' _ h := (inverse h).2
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have b : ContinuousOn (build s φ) domain :=
      fun _ hx => (smooth_build s φ hx.1).continuousAt.continuousWithinAt
    exact b.congr (fun _ hx => embed_val _ _ hx.1.le)
  continuousOn_invFun := by
    intro z hz
    exact ((smooth_unpack hz).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  open_source := by
    apply IsOpen.inter _ (isOpen_Ioo.preimage continuous_snd)
    exact isOpen_lt (show Continuous (fun q : Coord => t q.1) by unfold t; fun_prop)
      (continuous_const (y := (2:ℝ)))
  open_target := by
    have b := (swap_smooth s).continuous
    exact Complex.isOpen_slitPlane.preimage (show Continuous
      (fun z : S3 => (swap s z.val).2*cis (-φ)) by fun_prop)

theorem changes {s' φ' : ℝ} (h : p ∈ domain) (h' : embed s φ p ∈ range s' φ') :
    ContDiffAt ℝ ∞ (fun q => (chart s' φ').symm (chart s φ q)) p := by
  change (swap s' (embed s φ p).val).2*cis (-φ') ∈ Complex.slitPlane at h'
  rw [embed_val _ _ h.1.le] at h'
  apply ((smooth_unpack h').comp p (smooth_build s φ h.1)).congr_of_eventuallyEq
  filter_upwards [(chart s φ).open_source.eventually_mem h] with q hq
  exact congrArg (unpack s' φ') (embed_val s φ hq.1.le)

#print axioms inverse
#print axioms smooth_build
#print axioms smooth_unpack
#print axioms changes
end PC3461.Disk
end
