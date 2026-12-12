import SectionBasis

/- Eliminate the mixed equation and put the nonzero generator first. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PC3461.Section
open Polar PositiveReduction

variable {a b Λ x : ℝ} {d : OrbitData} {β : ℝ → Vec}
local notation "J" => Ioo a b
local notation "I" => Icc a b

theorem Equations.choose (e : Equations Λ a b d β) (hl : Λ < 0) :
    ∃ M : Mat, M.det=1 ∧ (∀ x ∈ J, generator d β x = M.col 0) ∧
      (∀ x ∈ I, (change M d).hAngular x = Mᵀ *ᵥ β x) ∧
      RegularSphericalData a b (change M d) ∧ VacuumEquations Λ a b (change M d) := by
  obtain ⟨w,hw,hc,hf⟩ := e.nonzero hl
  obtain ⟨M,hm,h⟩ := rotate hw
  have fo (y : ℝ) (hy : y ∈ I) :=
    form_transform M e.regular h hy (hf y hy)
  refine ⟨M,hm,fun y hy => (hc y hy).trans (funext h).symm,fo,
    Polar.regular hm e.regular,?_,?_⟩
  · intro y hy
    rw [radial_transform hm e.regular hy,determinant hm]
    exact e.radial y hy
  · intro y hy i j
    change Section.angular (change M d) y i j = _
    rw [angular_transform hm e.regular hy,fo y (Ioo_subset_Icc_self hy),determinant hm,
      first_transform M e.regular hy,Polar.gram]
    change _ = _ - _ * d.hRadial y * _ / 2 + _
    simp only [Matrix.mul_apply,Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two]
    simp only [Section.angular,e.angular y hy,Matrix.transpose_apply]
    ring

#print axioms Equations.choose
end PC3461.Section
end
