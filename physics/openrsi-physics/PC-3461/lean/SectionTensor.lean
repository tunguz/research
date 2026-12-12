import SectionRicci
import SectionReduction

/- The near-horizon equation Ric = h ⊗ h / 2 − sym ∇h + Λ γ with an arbitrary angular one-form. -/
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

def cov (d : OrbitData) (β : ℝ → Vec) (x : ℝ) (i j : Idx) : ℝ :=
  partialD i (fun y => one d β y j) x - ∑ k : Idx, Γ d x k i j * one d β x k

def HorizonEquation (Λ a b : ℝ) (d : OrbitData) (β : ℝ → Vec) : Prop :=
  ∀ x ∈ Ioo a b, ∀ i j : Idx, ric d x i j =
    one d β x i * one d β x j / 2 - (cov d β x i j + cov d β x j i)/2 + Λ * metric d x i j

theorem cov_radial (r : RegularSphericalData a b d) (hx : x ∈ J) :
    cov d β x none none = deriv d.hRadial x +
      deriv d.determinant x * d.hRadial x / (2*d.determinant x) := by
  simp [cov,christoffel r hx,Fintype.sum_option,symbol,partialD,one]
  ring

theorem cov_angular (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    cov d β x (some i) (some j) =
      d.determinant x * d.hRadial x * d.gramDerivative x i j / 2 := by
  simp [cov,christoffel r hx,Fintype.sum_option,symbol,partialD,one]
  ring

theorem cov_mixed (r : RegularSphericalData a b d) (hx : x ∈ J) (i : Fin 2) :
    cov d β x none (some i) + cov d β x (some i) none =
      deriv (fun y => β y i) x - (d.gramDerivative x *ᵥ (d.gramInverse x *ᵥ β x)) i := by
  simp only [cov,christoffel r hx,Fintype.sum_option,symbol,partialD,one,
    Option.elim_none,Option.elim_some,Matrix.mulVec_apply_eq_sum,Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [OrbitData.gramDerivative,OrbitData.gramInverse,OrbitData.gram] <;> ring

theorem HorizonEquation.reduction (h : HorizonEquation Λ a b d β)
    (r : RegularSphericalData a b d) (s : ∀ i, ContDiffOn ℝ ∞ (fun y => β y i) I) :
    Equations Λ a b d β := by
  refine ⟨r,s,?_,?_,?_⟩
  · intro x hx
    have e := h x hx none none
    rw [ri_radial r hx,cov_radial r hx] at e
    simp only [one,Option.elim_none,metric] at e
    rw [e]
    ring
  · intro x hx i
    have e := h x hx none (some i)
    rw [(ri_mixed r hx i).1,cov_mixed r hx i] at e
    simp only [one,Option.elim_none,Option.elim_some,metric] at e
    linear_combination 2 * e
  · intro x hx i j
    have e := h x hx (some i) (some j)
    rw [ri_angular r hx,cov_angular r hx,cov_angular r hx,symmetry d x j i] at e
    simp only [one,Option.elim_some,metric] at e
    rw [e]
    ring

theorem Equations.tensor (e : Equations Λ a b d β) : HorizonEquation Λ a b d β := by
  intro x hx i j
  have r := e.regular
  cases i <;> cases j
  · rw [ri_radial r hx,e.radial x hx,cov_radial r hx]
    simp only [one,Option.elim_none,metric]
    ring
  · rename_i i
    rw [(ri_mixed r hx i).1,cov_mixed r hx i,e.mixed x hx i]
    simp only [one,Option.elim_none,Option.elim_some,metric]
    ring
  · rename_i i
    rw [(ri_mixed r hx i).2,add_comm (cov _ _ _ _ _),cov_mixed r hx i,e.mixed x hx i]
    simp only [one,Option.elim_none,Option.elim_some,metric]
    ring
  · rename_i i j
    rw [ri_angular r hx,e.angular x hx,cov_angular r hx,cov_angular r hx,symmetry d x j i]
    simp only [one,Option.elim_some,metric]
    ring

theorem HorizonEquation.orient (h : HorizonEquation Λ a b d β)
    (r : RegularSphericalData a b d) (s : ∀ i, ContDiffOn ℝ ∞ (fun y => β y i) I) (hl : Λ < 0) :
    ∃ M : Mat, M.det=1 ∧ (∀ x ∈ J, generator d β x = M.col 0) ∧
      (∀ x ∈ I, (change M d).hAngular x = Mᵀ *ᵥ β x) ∧
      RegularSphericalData a b (change M d) ∧ VacuumEquations Λ a b (change M d) :=
  (h.reduction r s).choose hl

#print axioms cov_radial
#print axioms cov_angular
#print axioms cov_mixed
#print axioms HorizonEquation.reduction
#print axioms Equations.tensor
#print axioms HorizonEquation.orient
end PC3461.Section
end
