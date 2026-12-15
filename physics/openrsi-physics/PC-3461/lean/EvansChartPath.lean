import EvansChartJets
import EvansMetricPencil

/-! Realize the coordinate jets of the matrix pencil as derivatives of
a field, including both orders of differentiation in mixed entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol

variable (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) (ε : ℝ)

def response (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) : Response := ⟨p,Real.exp (w s * τ),physicalSum b s a p.r⟩

def shifted (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) (ε : ℝ) (k : Idx) (z : ℝ) : Tensor ℝ :=
  (response b s a (advance τ k z) (slide p k z)).path ε

theorem shifted_zero (k : Idx) :
    shifted b s a τ p ε k 0 = (response b s a τ p).path ε := by
  rw [shifted,advance_zero,slide_zero]

theorem shifted_g (k : Idx) (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (i j : Idx) :
    HasDerivAt (fun z => (shifted b s a τ p ε k z).g i j)
      (((response b s a τ p).path ε).d k i j) 0 :=
  (chart_deriv (met i j) p k).add ((W_deriv b s a τ p hp hw i j k).const_mul ε)

theorem shifted_d (k : Idx) (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (l i j : Idx) :
    HasDerivAt (fun z => (shifted b s a τ p ε k z).d l i j)
      (((response b s a τ p).path ε).dd k l i j) 0 :=
  (chart_second (met i j) p k l).add ((W_second b s a τ p hp hw i j k l).const_mul ε)

theorem path_g_symm (i j : Idx) :
    ((response b s a τ p).path ε).g i j = ((response b s a τ p).path ε).g j i := by
  let R := response b s a τ p
  change R.line (met i j).v (fun t => (top i j t).v) ε =
    R.line (met j i).v (fun t => (top j i t).v) ε
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [top,met_symm i j,h]

theorem path_d_symm (k i j : Idx) :
    ((response b s a τ p).path ε).d k i j = ((response b s a τ p).path ε).d k j i := by
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [Response.path,velocity,top,bottom,met_symm i j,h]

theorem path_dd_symm (k l i j : Idx) :
    ((response b s a τ p).path ε).dd k l i j = ((response b s a τ p).path ε).dd k l j i := by
  have h : orient i j = orient j i := funext (orient_symm i j)
  simp only [Response.path,hessian,velocity,acceleration,top,bottom,met_symm i j,h]

theorem second_comm (f : Function2) (k l : Idx) : second f k l = second f l k := by
  fin_cases k <;> fin_cases l <;> rfl

theorem hessian_comm (i j : Idx) (t : Dir) (k l : Idx) :
    hessian i j t k l = hessian i j t l k := by
  fin_cases k <;> fin_cases l <;> rfl

theorem path_dd_comm (k l i j : Idx) :
    ((response b s a τ p).path ε).dd k l i j = ((response b s a τ p).path ε).dd l k i j := by
  simp only [Response.path,second_comm _ k l,hessian_comm _ _ _ k l]

#print axioms shifted_zero
#print axioms shifted_g
#print axioms shifted_d
#print axioms path_g_symm
#print axioms path_d_symm
#print axioms path_dd_symm
#print axioms path_dd_comm
end PC3461.Evans.Symbol
