import NormAxes

/- The inverse images of the two normalized rods specify one signed
basis in the original coordinates. Changing both signs simultaneously
leaves every period group unchanged. -/
open Set Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PC3461.Norm
open Global AdSGeometry

variable {Λ a b : ℝ} {d : OrbitData} {n : ℕ} [NeZero n]

namespace Frame
variable (p : Frame Λ a b d)

def periods (q : (ZMod n)ˣ) := Lens.periodGroup q (p.rod 1) (p.rod (-1))

theorem period_map (q : (ZMod n)ˣ) :
    (p.periods q).map p.angles.toLinearMap.toAddMonoidHom = group p.space q := by
  have e : p.angles.toLinearMap.toAddMonoidHom.comp (Lens.basis (p.rod 1) (p.rod (-1))) =
      rods p.space := by
    apply AddMonoidHom.ext
    intro z
    change p.angles (z.1 • p.rod 1 + z.2 • p.rod (-1)) = _
    rw [map_add,map_smul,map_smul,rod,rod,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  rw [periods,Lens.periodGroup,AddSubgroup.map_map,e]
  rfl

theorem period_neg (q : (ZMod n)ˣ) :
    Lens.periodGroup q (-p.rod 1) (-p.rod (-1)) = p.periods q := by
  have e (z : ℝ × ℝ) : Lens.basis (-p.rod 1) (-p.rod (-1)) z =
      Lens.basis (p.rod 1) (p.rod (-1)) (-z) := by simp [Lens.basis]
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨-z,(LensLattice.lattice q).neg_mem hz,(e z).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨-z,(LensLattice.lattice q).neg_mem hz,by rw [e,neg_neg]⟩

def project (q : (ZMod n)ˣ) (x : E) := projection p.space q (p.change x)

theorem period_iff (q : (ZMod n)ˣ) {x y : E} (hx : ξ x ∈ Ioo a b) (hy : ξ y ∈ Ioo a b) :
    p.project q x = p.project q y ↔ ∃ w ∈ p.periods q, y = shift x w := by
  rw [project,project,projects p.twisted q _ _ ((p.maps x).mpr hx) ((p.maps y).mpr hy),
    ← p.period_map]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,e⟩
    exact ⟨w,hw,Function.LeftInverse.injective p.left_inverse (e.trans (p.turns x w).symm)⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨_,⟨w,hw,rfl⟩,p.turns x w⟩

theorem axis_left : RegularAxis a b a d (p.rod 1) := by
  simpa only [first] using p.regular_rod (by norm_num : (1:ℝ)^2=1)

theorem axis_right : RegularAxis a b b d (p.rod (-1)) := by
  simpa only [neg_neg,p.last] using p.regular_rod (by norm_num : (-1:ℝ)^2=1)

#print axioms period_map
#print axioms period_neg
#print axioms period_iff
end Frame

/-- Start with the unchanged smooth orbit hypotheses at any negative
cosmological constant. The resulting normalized chart has the
rescaled physical metric, the original horizon one-form, and the exact
period relations for every finite compatible quotient. -/
theorem normalize (hl : Λ < 0) (reg : RegularSphericalData a b d)
    (vac : VacuumEquations Λ a b d) :
    ∃ p : Frame Λ a b d, Full p.space ∧ Twisted p.space ∧
      ContDiff ℝ ∞ p.change ∧ ContDiff ℝ ∞ p.undo ∧ Function.Bijective p.change ∧
      (∀ x, p.change x ∈ band ↔ ξ x ∈ Ioo a b) ∧
      (∀ x, ξ x ∈ Ioo a b → ∀ y z, p.space.chart.g (p.change x)
        (D p.change x y) (D p.change x z) = -Λ*metric d p.c x y z) ∧
      (∀ x, ξ x ∈ Ioo a b → ∀ y ∈ V,
        oneForm p.space.chart (p.change x) (D p.change x y) = form d x y) ∧
      RegularAxis a b a d (p.rod 1) ∧ RegularAxis a b b d (p.rod (-1)) ∧
      ∀ (n : ℕ) [NeZero n] (q : (ZMod n)ˣ) x y, ξ x ∈ Ioo a b → ξ y ∈ Ioo a b →
        (p.project q x = p.project q y ↔ ∃ w ∈ p.periods q, y = shift x w) := by
  obtain ⟨p⟩ := exists_frame hl reg vac
  exact ⟨p,p.full,p.twisted,p.smooth_pair.1,p.smooth_pair.2,p.homeo.bijective,
    p.maps,fun _ hx => p.pullback hx,fun _ hx _ hy => p.pullback_form hx hy,
    p.axis_left,p.axis_right,fun _ _ q _ _ hx hy => p.period_iff q hx hy⟩

#print axioms normalize
end PC3461.Norm
end
