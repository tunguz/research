import Turns.AxisFourier
import Turns.Walk

/-! # Laurent coordinates for the walk determinant

Each site gives three exponents, in order from the outer Laurent polynomial
to the inner one. This specialization carries straight steps to the Fourier
phases and identifies the two notions of constant term.
-/

noncomputable section

namespace Turns.Axis

open AddMonoidAlgebra

private def xyz (v : Walk.Site) : AxisRing ℂ := single (v 0) (single (v 1) (single (v 2) 1))

private def phases : Multiplicative Walk.Site →* AxisRing ℂ where
  toFun x := xyz x.toAdd
  map_one' := rfl
  map_mul' x y := by
    change xyz (x.toAdd + y.toAdd) = xyz x.toAdd * xyz y.toAdd
    simp only [xyz, single_mul_single, Pi.add_apply, one_mul]

/-- Express a lattice monomial as three nested Laurent monomials. -/
def nest : Walk.Laurent ℂ →+* AxisRing ℂ :=
  liftNCRingHom embed phases (fun x y => mul_comm (embed x) (phases y))

theorem nest_single (v : Walk.Site) (a : ℂ) :
    nest (single v a) = single (v 0) (single (v 1) (single (v 2) a)) := by
  erw [nest, liftNCRingHom_single]
  change single 0 (single 0 (single 0 a)) * xyz v = _
  simp only [xyz, single_mul_single, zero_add, mul_one]

/-- A signed coordinate step gives precisely the corresponding Fourier phase. -/
theorem nest_step (u : Walk.Ray) (a : ℂ) :
    nest (single (Walk.step u) a) = axisPhase u.1 (if u.2 then 1 else -1) * embed a := by
  erw [nest, liftNCRingHom_single]
  refine (mul_comm (embed a) (phases (.ofAdd (Walk.step u)))).trans ?_
  congr 1
  rcases u with ⟨i, s⟩
  fin_cases i <;> rfl

/-- Projecting in three variables selects the coefficient at the origin. -/
theorem project_nest (p : Walk.Laurent ℂ) : project (nest p) = p.coeff 0 := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [nest_single]
    change ((((single (v 0) (single (v 1) (single (v 2) a))).coeff 0).coeff 0).coeff 0) =
      (single v a).coeff 0
    have he : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl, rfl⟩
      · intro h
        funext i
        fin_cases i <;> simp [h]
    by_cases hx : v 0 = 0 <;> by_cases hy : v 1 = 0 <;> by_cases hz : v 2 = 0 <;>
      simp [-LaurentPolynomial.single_eq_C_mul_T, coeff_single, Finsupp.single_apply, he, hx, hy, hz]

end Turns.Axis

end
