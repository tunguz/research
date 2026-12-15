import EvansDisplacementLaw

/-! Radial gauge displacements satisfy all five constraints at every
positive radius. This check uses only the explicit coefficient tables. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384
open Matrix
noncomputable section
namespace PC3461.Evans.Symbol

private theorem gauge_constraints_test : ∀ i j,
    (Scalar.sum fun k => (codazzi i k).expr * (disp k j).expr).test ⟨2^512,52,5⟩ = true := by
  decide +kernel

theorem gauge_constraints {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    constraintMatrix y u * G y u = 0 := by
  let p : Domain := ⟨⟨y,u,0⟩,hy,hu,by norm_num⟩
  ext i j
  have h := Scalar.sound (gauge_constraints_test i j) p
  simp only [Scalar.val_sum,Scalar.val_mul,Fraction.expr_eq _ (codazzi_radial _ _),
    Fraction.expr_eq _ (disp_radial _ _)] at h
  exact h

#print axioms gauge_constraints
end PC3461.Evans.Symbol
