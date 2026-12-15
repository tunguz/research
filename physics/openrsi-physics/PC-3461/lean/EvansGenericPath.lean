import EvansGenericWeights

/-! Coordinate jets of the metric family for any global radial solution. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

variable (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) (ε : ℝ)

def generic (u : ℝ) (J : ℝ → Jet) (τ : ℝ) (p : Domain) (ε : ℝ) (k : Idx) (z : ℝ) : Tensor ℝ :=
  (solution u J (advance τ k z) (slide p k z)).path ε

theorem generic_zero (k : Idx) :
    generic u J τ p ε k 0 = (solution u J τ p).path ε := by
  rw [generic,advance_zero,slide_zero]

theorem generic_g (k : Idx) (hJ : isRadial u J) (hw : p.w = u) (i j : Idx) :
    HasDerivAt (fun z => (generic u J τ p ε k z).g i j)
      (((solution u J τ p).path ε).d k i j) 0 :=
  (chart_deriv (met i j) p k).add ((solution_first u J τ p k hJ hw i j).const_mul ε)

theorem generic_d (k : Idx) (hJ : isRadial u J) (hw : p.w = u) (l i j : Idx) :
    HasDerivAt (fun z => (generic u J τ p ε k z).d l i j)
      (((solution u J τ p).path ε).dd k l i j) 0 :=
  (chart_second (met i j) p k l).add ((solution_second u J τ p k hJ hw l i j).const_mul ε)

theorem generic_g_symm (i j : Idx) :
    ((solution u J τ p).path ε).g i j = ((solution u J τ p).path ε).g j i := by
  let R := solution u J τ p
  change R.line (met i j).v (fun t => (top i j t).v) ε =
    R.line (met j i).v (fun t => (top j i t).v) ε
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [top,met_symm i j,h]

theorem generic_d_symm (k i j : Idx) :
    ((solution u J τ p).path ε).d k i j = ((solution u J τ p).path ε).d k j i := by
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [Response.path,velocity,top,bottom,met_symm i j,h]

theorem generic_dd_symm (k l i j : Idx) :
    ((solution u J τ p).path ε).dd k l i j = ((solution u J τ p).path ε).dd k l j i := by
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [Response.path,hessian,velocity,acceleration,top,bottom,met_symm i j,h]

theorem generic_dd_comm (k l i j : Idx) :
    ((solution u J τ p).path ε).dd k l i j = ((solution u J τ p).path ε).dd l k i j := by
  simp only [Response.path,second_comm _ k l,hessian_comm _ _ _ k l]

#print axioms generic_zero
#print axioms generic_g
#print axioms generic_d
#print axioms generic_g_symm
#print axioms generic_d_symm
#print axioms generic_dd_symm
#print axioms generic_dd_comm
end PC3461.Evans.Symbol
