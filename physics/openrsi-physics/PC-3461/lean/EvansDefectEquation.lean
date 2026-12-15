import EvansPrincipalSymbol
import EvansOffShell
import EvansJoinedEquation

/-! Evaluate the linearized coordinate equations on a radial profile
before imposing the second-order system or any constraint. -/
open Matrix Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans.Symbol

section
variable {u : ℝ} {J : ℝ → Jet} {E : ℝ → Fin 10 → ℝ}
  (hJ : offShell u J E) (τ : ℝ) (p : Domain) (ε : ℝ) (hw : p.w = u)

include hJ hw

theorem off_partial (k i j : Idx) :
    partialAt k (fun t q => pencilAt (solution u J) ε t q i j) τ p =
    ((solution u J τ p).path ε).d k i j :=
  (offShell_g u J E τ p ε k hJ hw i j).deriv

theorem off_gamma (i j l : Idx) :
    Christoffel (pencilAt (solution u J) ε) i j l τ p =
    ((solution u J τ p).path ε).gamma i j l := by
  simp only [Christoffel,off_partial hJ τ p ε hw,Tensor.gamma,Tensor.up,add5_real]
  rfl

theorem off_gamma_deriv (hu : IsUnit (pencilAt (solution u J) ε τ p)) (k i j l : Idx) :
    HasDerivAt (fun z => Christoffel (pencilAt (solution u J) ε) i j l
      (advance τ k z) (slide p k z))
      (((solution u J τ p).perturbed (E p.r) ε).gammaD k i j l) 0 := by
  let U := fun z => (solution u J (advance τ k z) (slide p k z)).perturbed (E p.r) ε
  have hz : U 0 = (solution u J τ p).perturbed (E p.r) ε := by
    simp only [U,advance_zero,slide_zero]
  have h := Tensor.gamma_deriv (k := k) hz hu (fun _ => rfl)
    (offShell_g u J E τ p ε k hJ hw) (offShell_d u J E τ p ε k hJ hw) i j l
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun z => off_gamma hJ _ _ ε ((slide_w p k z).trans hw) i j l

theorem off_coordinate (hu : IsUnit (pencilAt (solution u J) ε τ p)) (i j : Idx) :
    Einstein (pencilAt (solution u J) ε) i j τ p =
      (solution u J τ p).offEquation (E p.r) i j ε := by
  have hs : ((solution u J τ p).path ε).Symm :=
    ⟨inverse_symm _ (generic_g_symm u J τ p ε), generic_d_symm u J τ p ε,
      generic_dd_symm u J τ p ε, generic_dd_comm u J τ p ε⟩
  have hh : ((solution u J τ p).perturbed (E p.r) ε).Symm :=
    Tensor.bump_symm hs _ _ (driver_symm p (E p.r))
  rw [Response.offEquation,Tensor.standard hh]
  have hd (k l i j : Idx) :
      partialAt k (Christoffel (pencilAt (solution u J) ε) l i j) τ p =
      ((solution u J τ p).perturbed (E p.r) ε).gammaD k l i j :=
    (off_gamma_deriv hJ τ p ε hw hu k l i j).deriv
  simp only [Einstein,Ricci,hd,off_gamma hJ τ p ε hw,Tensor.ric]
  rfl

theorem off_linearization (i j : Idx) :
    HasDerivAt (fun ε => Einstein (pencilAt (solution u J) ε) i j τ p)
      (Real.exp (u * τ) * ((∑ k, (constraintForm i j k).val p *
        ((constraintMatrix p.r u) *ᵥ J p.r) k) +
        principal (driver p (E p.r)) (inverse p) i j)) 0 := by
  subst u
  apply (off_residual (solution p.w J τ p) (E p.r) i j).congr_of_eventuallyEq
  filter_upwards [(solution p.w J τ p).pencil_unit] with e hu
  exact off_coordinate hJ τ p e rfl hu i j

end
#print axioms off_gamma_deriv
#print axioms off_coordinate
#print axioms off_linearization
end PC3461.Evans.Symbol
