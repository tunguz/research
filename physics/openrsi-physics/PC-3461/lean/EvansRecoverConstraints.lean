import EvansFieldEquation

/-! At latitude m=1/2 the five radial components read off all five
constraints diagonally, with weights 1/(2r) and -1/(6r²). This gives
necessity as well as sufficiency on the radial solution jets. -/
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace PC3461.Evans.Symbol

theorem constraintForm_half (p : Domain) (hm : p.m = 1/2) (v : Idx → ℝ) (i : Idx) :
    (∑ k, (constraintForm i 4 k).val p * v k) =
      (if i = 4 then -(1/6) * p.r⁻¹ ^ 2 else (1/2) * p.r⁻¹) * v i := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ,constraintForm,Den.val,hm,Scalar.val_nat 3 p,
    Scalar.val_nat 4 p]

theorem recover_constraints (R : Response) (hm : R.p.m = 1/2) (he : R.e ≠ 0)
    (h : ∀ i, HasDerivAt (R.equation i 4) 0 0) :
    constraintMatrix R.p.r R.p.w *ᵥ R.J = 0 := by
  funext i
  have hz := (full_residual R i 4).unique (h i)
  rw [constraintForm_half R.p hm] at hz
  refine (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left he)).resolve_left ?_
  have hr := R.p.hr
  split
  · exact mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (by positivity)
  · positivity

theorem full_vacuum_iff (R : Response) (hm : R.p.m = 1/2) (he : R.e ≠ 0) :
    (∀ i j, HasDerivAt (R.equation i j) 0 0) ↔ constraintMatrix R.p.r R.p.w *ᵥ R.J = 0 :=
  ⟨fun h => recover_constraints R hm he (fun i => h i 4), full_vacuum R⟩

#print axioms constraintForm_half
#print axioms recover_constraints
#print axioms full_vacuum_iff
end PC3461.Evans.Symbol
