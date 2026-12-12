import DiskCharts

/- Connecting radial displacements and angular velocities to derivatives
of the ordinary complex phases. The branch cut moves with the point,
so every nonzero transverse coordinate is covered. -/
open Set Filter Topology
open scoped Real ContDiff
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Disk
open Global

def turns (s u v : ℝ) :=
  if s=1 then (u/(2*π),v/(2*π)) else (v/(2*π),u/(2*π))
def moved (θ : ℝ) (z : Base) := cart z * cis (-θ)
def phase (θ : ℝ) (z : Base) := Complex.arg (moved θ z) + θ

theorem moved_norm (θ : ℝ) (z : Base) : ‖moved θ z‖ = ‖cart z‖ := by
  simp [moved,cis_norm]
theorem slit {z : Base} (hz : 0 < t z) :
    moved (cart z).arg z ∈ Complex.slitPlane := by
  have hc : 0 < ‖cart z‖ := by nlinarith [cart_sq z,norm_nonneg (cart z)]
  have he : moved (cart z).arg z = (‖cart z‖:ℂ) := by
    unfold moved
    calc
      _ = (‖cart z‖:ℂ) * cis (cart z).arg * cis (-(cart z).arg) :=
        congrArg (· * cis (-(cart z).arg)) (Complex.norm_mul_exp_arg_mul_I _).symm
      _ = _ := by rw [mul_assoc,← cis_add,add_neg_cancel,cis_zero,mul_one]
  rw [he]
  exact Or.inl (by simpa using hc)
theorem cart_cis (θ : ℝ) (z : Base) :
    (Real.sqrt (t z/2):ℂ)*cis (phase θ z) = transverse z := by
  have e : Real.sqrt (t z/2) = ‖moved θ z‖/Real.sqrt 2 := by
    rw [Real.sqrt_div (tt _),← cart_sq,moved_norm,Real.sqrt_sq (norm_nonneg _)]
  rw [e,Complex.ofReal_div,phase,cis_add,div_mul_eq_mul_div,← mul_assoc]
  have a : (‖moved θ z‖:ℂ)*cis (moved θ z).arg = moved θ z := Complex.norm_mul_exp_arg_mul_I _
  rw [a,moved,mul_assoc,← cis_add,neg_add_cancel,cis_zero,mul_one,transverse]

theorem point_embed {s : ℝ} (hs : s^2 = 1) (φ θ : ℝ) {p : Coord} (hp : p ∈ domain) :
    Global.point (Disk.point s (t p.1)) (turns s (phase θ p.1) (φ+p.2)) = embed s φ p := by
  have hx := maps hs (show t p.1 ∈ segment from ⟨tt _,hp.1.le⟩)
  apply Subtype.ext
  rw [embed_val _ _ hp.1.le,build]
  rcases sq_eq_one_iff.mp hs with h|h
  · subst s
    simp only [turns,ite_true,point_radians hx,swap]
    have e : 1 + Disk.point 1 (t p.1) = t p.1 := by unfold Disk.point line; ring
    have f : 1 - Disk.point 1 (t p.1) = 2-t p.1 := by unfold Disk.point line; ring
    rw [e,f]
    exact Prod.ext (cart_cis _ _) rfl
  · subst s
    have h : (-1:ℝ) ≠ 1 := by norm_num
    simp only [turns,ite_eq_right h,point_radians hx,swap,Prod.swap_prod_mk]
    have e : 1 - Disk.point (-1) (t p.1) = t p.1 := by unfold Disk.point line; ring
    have f : 1 + Disk.point (-1) (t p.1) = 2-t p.1 := by unfold Disk.point line; ring
    rw [e,f]
    exact Prod.ext rfl (cart_cis _ _)

theorem axes {s : ℝ} (hs : s^2 = 1) (z : S3) (hz : coord z = -s) :
    ∃ φ, embed s φ 0 = z := by
  obtain ⟨w,hw⟩ := point_surj z
  rw [hz] at hw
  have m := endpoint hs
  rcases sq_eq_one_iff.mp hs with h|h
  · subst s
    refine ⟨2*π*w.2,?_⟩
    rw [← hw]
    apply Subtype.ext
    rw [point_val m,embed_val _ _ (by norm_num [t])]
    norm_num [build,swap,transverse,cart,cis,size,t]
  · subst s
    refine ⟨2*π*w.1,?_⟩
    rw [← hw]
    apply Subtype.ext
    rw [point_val m,embed_val _ _ (by norm_num [t])]
    norm_num [build,swap,transverse,cart,cis,size,t]

def path (z : Base) (v : Vel) (y : ℝ) : Base :=
  (z.1+y*v.1,z.2+y*v.2.1)

theorem radial_rate (z : Base) (v : Vel) (s : ℝ) :
    HasDerivAt (fun y => Disk.point s (t (path z v y))) (dx s z v) 0 := by
  have a := ((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add z.1
  have b := ((hasDerivAt_id' (0:ℝ)).mul_const v.2.1).const_add z.2
  apply ((dpt s _).comp 0 ((a.fun_pow 2).fun_add (b.fun_pow 2))).congr_deriv
  simp [dx,r]
  ring

theorem angular_rate (z : Base) (v : Vel) (θ : ℝ) (h : moved θ z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => phase θ (path z v y)) (angle z v) 0 := by
  let w := cart (v.1,v.2.1)
  let f := fun y : ℂ => (cart z+y*w)*cis (-θ)
  have df : HasDerivAt f (w*cis (-θ)) ((0:ℝ):ℂ) := by
    simpa only [one_mul] using! (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const w).const_add
      (cart z)).mul_const (cis (-θ))
  have fe : f ((0:ℝ):ℂ)=moved θ z := by simp [f,moved]
  have lg := (df.clog (by rw [fe]; exact h)).comp_ofReal
  have di := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ lg).add_const θ
  have ew : w*cis (-θ)/f ((0:ℝ):ℂ) = w/cart z := by
    rw [fe,moved,mul_div_mul_right _ _ (cis_ne _)]
  rw [ew] at di
  refine (di.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Complex.imCLM_apply,Complex.div_im,Complex.normSq_eq_norm_sq,cart_sq]
    simp [w,cart,angle,j,sub_div,mul_comm]
  · filter_upwards with y
    rw [Function.comp_apply,Complex.imCLM_apply,Complex.log_im]
    have ev : f (y:ℂ) = moved θ (path z v y) := by
      simp only [f,moved,path,cart,w,Complex.ofReal_add,Complex.ofReal_mul]
      ring
    rw [ev,phase]

#print axioms point_embed
#print axioms axes
#print axioms radial_rate
#print axioms angular_rate
end PC3461.Disk
end
