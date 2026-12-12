import NormPull

/- Pulling the normalized primitive rods back through the diagonal
change of basis gives regular axes for the original Gram matrix.
No choice of angular period is assumed to survive the normalization. -/
open Set Filter Topology BiaxialHorizon Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Norm.Frame
open Global AdSGeometry PositiveReduction

variable {Λ a b x s : ℝ} {d : OrbitData} (p : Frame Λ a b d)

private theorem norm_diff (h : RegularSphericalData a b d) (u : Plane) :
    DifferentiableOn ℝ (d.axisNormSquared u) (Icc a b) := by
  have g := h.smooth_g11.differentiableOn (by simp)
  have y := h.smooth_g12.differentiableOn (by simp)
  have z := h.smooth_g22.differentiableOn (by simp)
  change DifferentiableOn ℝ (fun t => d.axisNormSquared u t) (Icc a b)
  simp [OrbitData.axisNormSquared,Matrix.mulVec_apply_eq_sum,dotProduct,
    Fin.sum_univ_two,OrbitData.gram]
  fun_prop

include p in
private theorem slope {f g : ℝ → ℝ} {k : ℝ} (hx : x ∈ I)
    (df : DifferentiableOn ℝ f (Icc a b)) (e : ∀ y ∈ I, g y = k*f (φ a b y)) :
    derivWithin g I x = k*(derivWithin f (Icc a b) (φ a b x)*(1/α a b)) := by
  have sub : MapsTo (φ a b) I (Icc a b) := fun y hy => (p.closed y).mpr hy
  have h := ((df _ (sub hx)).hasDerivWithinAt.comp x (dφ a b x).hasDerivWithinAt sub).const_mul k
  have eq : EqOn g (fun y => k*f (φ a b y)) I := fun _ hy => e _ hy
  rw [derivWithin_congr eq (eq hx)]
  exact h.derivWithin (uniqueDiffOn_Icc p.model.ordered x hx)

theorem no_cone (hx : x ∈ I) (u : Plane) :
    derivWithin p.space.data.determinant I x *
      derivWithin (p.space.data.axisNormSquared (p.angles u)) I x =
    derivWithin d.determinant (Icc a b) (φ a b x) *
      derivWithin (d.axisNormSquared u) (Icc a b) (φ a b x) := by
  rw [p.slope hx ((smoothD p.reg).differentiableOn (by simp)) (fun _ hy => p.determinant hy),
    p.slope (g := p.space.data.axisNormSquared (p.angles u)) (k := -Λ) hx
      (norm_diff p.reg u) (fun _ hy => p.gram hy u u)]
  have l := p.neg.ne
  have t := p.alpha_pos
  field_simp

theorem collapse (hx : x ∈ I) (u : Plane) :
    (p.space.data.gram x).mulVec (p.angles u) = 0 ↔ (d.gram (φ a b x)).mulVec u = 0 := by
  constructor
  · intro h
    have he (w : Plane) : LensAxes.pair d (φ a b x) w u = 0 := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr p.neg.ne)
      rw [← p.gram hx w u,LensAxes.pair,h,dotProduct_zero,mul_zero]
    ext i
    simpa [LensAxes.pair] using he (Pi.single i 1)
  intro h
  have he (w : Plane) : LensAxes.pair p.space.data x w (p.angles u) = 0 := by
    obtain ⟨z,rfl⟩ := p.angles.surjective w
    rw [p.gram hx,LensAxes.pair,h,dotProduct_zero,mul_zero]
  ext i
  simpa [LensAxes.pair] using he (Pi.single i 1)

theorem axis_iff (hs : s^2 = 1) (u : Plane) :
    RegularAxis a b (φ a b (-s)) d u ↔
      RegularAxis (-1) 1 (-s) p.space.data (p.angles u) := by
  have hi := Disk.endpoint hs
  have tr : 0 < d.g11 (φ a b (-s))+d.g22 (φ a b (-s)) := by
    obtain ⟨_,_,hl,hr,_⟩ := p.reg.independent_axes
    rcases sq_eq_one_iff.mp hs with rfl|rfl
    · rw [first]
      exact hl.positive_trace
    rw [neg_neg,p.last]
    exact hr.positive_trace
  have tn := (Disk.regular_rod p.twisted hs).positive_trace
  exact ⟨fun h => ⟨tn,(p.collapse hi u).mpr h.collapses,(p.no_cone hi u).trans h.no_conical_defect⟩,
    fun h => ⟨tr,(p.collapse hi u).mp h.collapses,(p.no_cone hi u).symm.trans h.no_conical_defect⟩⟩

def rod (s : ℝ) := p.angles.symm (Disk.rod p.space s)

theorem regular_rod (hs : s^2 = 1) : RegularAxis a b (φ a b (-s)) d (p.rod s) := by
  rw [p.axis_iff hs,rod,LinearEquiv.apply_symm_apply]
  exact Disk.regular_rod p.twisted hs

theorem primitive (hs : s^2 = 1) (u : Plane) (h : RegularAxis a b (φ a b (-s)) d u) :
    u = p.rod s ∨ u = -p.rod s := by
  have e := LensAxes.unique p.twisted.regular (Disk.endpoint hs)
    ((p.axis_iff hs u).mp h) (Disk.regular_rod p.twisted hs)
  simpa only [rod,LinearEquiv.symm_apply_apply,map_neg] using
    e.imp (congrArg p.angles.symm) (congrArg p.angles.symm)

#print axioms no_cone
#print axioms axis_iff
#print axioms regular_rod
#print axioms primitive
end PC3461.Norm.Frame
end
