import NegativeClassification

/-! Local proposal for a true replacement of the two-sign affineness
target. Only the existing challenge predicates enter the statement.
At a negative constant this refutes universality. Individual affine
solutions can still exist. -/
open Set BiaxialHorizon
set_option autoImplicit false
namespace PC3461

theorem affineness_iff_positive (Λ : ℝ) (hΛ : Λ ≠ 0) :
    (∀ (a b : ℝ) (d : OrbitData), RegularSphericalData a b d →
      VacuumEquations Λ a b d →
      ∃ m s : ℝ, EqOn d.gamma (fun x => m + s*x) (Icc a b)) ↔ 0 < Λ := by
  constructor
  · intro all
    rcases lt_or_gt_of_ne hΛ with hneg | hpos
    · obtain ⟨d,reg,vac,n⟩ := Negative.non_affine hneg
      exact False.elim (n (all (-1) 1 d reg vac))
    exact hpos
  intro hpos a b d reg vac
  exact PositiveReduction.positive_affine hpos reg vac

#print axioms affineness_iff_positive
end PC3461
