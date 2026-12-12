import GlobalClassification

/- An open partial homeomorphism between the interval times the
phase torus and the regular sphere. The inverse is continuous across
any branch cut of the complex argument because its values are phases. -/
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace PC3461.Global
open LensTorus

def toroidal (z : ℝ × Torus) := rotateS z.2 (initial z.1)

def bearing (z : ℂ) : UnitAddCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp z.arg)

def bearings (z : S3) : Torus := (bearing z.val.1,bearing z.val.2)

theorem bearing_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt bearing z := by
  have h : ContinuousAt (fun t : ℂ => Circle.exp t.arg) z :=
    AddCircle.homeomorphCircle'.continuous.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.continuousAt.comp h

theorem bearing_exp (z : ℂ) : (bearing z).toCircle = Circle.exp z.arg := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero,bearing,Homeomorph.apply_symm_apply]

theorem bearings_right (z : S3) : toroidal (coord z,bearings z) = z := by
  apply Subtype.ext
  have hz : ‖z.val.1‖^2 + ‖z.val.2‖^2 = 1 := z.property
  have e1 : (1+coord z)/2 = ‖z.val.1‖^2 := by unfold coord; linarith
  have e2 : (1-coord z)/2 = ‖z.val.2‖^2 := by unfold coord; linarith
  change rotate (bearings z) (initial (coord z)).val = _
  rw [initial_val (coord_mem z)]
  simp only [rotate,radii,bearings,bearing_exp,Circle.coe_exp,e1,e2,Real.sqrt_sq (norm_nonneg _)]
  ext1 <;> dsimp <;> rw [mul_comm,Complex.norm_mul_exp_arg_mul_I]

theorem toroidal_coord {z : ℝ × Torus} (hz : z.1 ∈ J) :
    coord (toroidal z) = z.1 := by
  obtain ⟨w,hw⟩ := LensLattice.surjective z.2
  unfold toroidal
  rw [← hw]
  exact coord_point (Ioo_subset_Icc_self hz) w

theorem bearings_cont {z : S3} (hz : coord z ∈ J) : ContinuousAt bearings z := by
  have norm : ‖z.val.1‖^2 + ‖z.val.2‖^2 = 1 := z.property
  obtain ⟨l,r⟩ := hz
  unfold coord at l r
  have left : z.val.1 ≠ 0 := by
    intro eq
    rw [eq,norm_zero] at norm l
    linarith
  have right : z.val.2 ≠ 0 := by
    intro eq
    rw [eq,norm_zero] at norm r
    linarith
  exact ((bearing_cont left).comp (f := fun s : S3 => s.val.1) (continuous_fst.comp continuous_subtype_val).continuousAt).prodMk
    ((bearing_cont right).comp (f := fun s : S3 => s.val.2) (continuous_snd.comp continuous_subtype_val).continuousAt)

def polar : OpenPartialHomeomorph (ℝ × Torus) S3 where
  toFun := toroidal
  invFun z := (coord z,bearings z)
  source := {z | z.1 ∈ J}
  target := {z | coord z ∈ J}
  map_source' z hz := by change coord (toroidal z) ∈ J; rwa [toroidal_coord hz]
  map_target' _ hz := hz
  left_inv' z hz := by
    have e := bearings_right (toroidal z)
    rw [toroidal_coord hz] at e
    exact Prod.ext (toroidal_coord hz) (initial_free hz e)
  right_inv' z _ := bearings_right z
  open_source := isOpen_Ioo.preimage continuous_fst
  open_target := isOpen_Ioo.preimage coord_cont
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have eq : EqOn (Subtype.val ∘ toroidal)
        (fun z : ℝ × Torus => rotate z.2 (radii z.1)) {z | z.1 ∈ J} := by
      intro z hz
      change rotate z.2 (initial z.1).val = _
      rw [initial_val (Ioo_subset_Icc_self hz)]
    apply ContinuousOn.congr _ eq
    unfold rotate radii
    fun_prop
  continuousOn_invFun := fun _ hz =>
    (coord_cont.continuousAt.prodMk (bearings_cont hz)).continuousWithinAt

#print axioms bearings_right
#print axioms polar
end PC3461.Global
end
