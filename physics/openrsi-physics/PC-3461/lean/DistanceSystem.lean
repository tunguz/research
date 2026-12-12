import DistanceRicci
import PolarAxes

/- The full proper-distance tensor equation implies the exact original orbit hypotheses, with the physical collapsing vectors. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

theorem chart (g : k.Geometry) : Link k g.data (Raw.Geometry.beta k) := by
  refine ⟨⟨g⟩,g.regular,g.smooth_beta,fun _ ht => (g.pull ht).1.symm,?_,
    fun _ ht => (g.pull ht).2.2.symm⟩
  intro t ht
  rw [mul_comm,g.radial_pull ht]

namespace Link
variable (l : Link k d β)
include l

theorem ric_law (ht : t ∈ Ioo 0 k.L) (i j : Idx) :
    ric k t i j = weight k t i * weight k t j * Section.ric d (k.volume t) i j := by
  have hx := l.inside ht
  cases i <;> cases j
  · rw [l.radial_ricci ht,ri_radial l.regular hx,sq]
    rfl
  · rename_i j
    rw [(l.mixed ht j).1,(ri_mixed l.regular hx j).1,mul_zero]
  · rename_i i
    rw [(l.mixed ht i).2,(ri_mixed l.regular hx i).2,mul_zero]
  · rw [l.angular_ricci ht,ri_angular l.regular hx]
    simp [weight]

theorem reduction (e : Equation Λ k) :
    Section.HorizonEquation Λ 0 k.b d β := by
  intro x hx i j
  rw [← l.geometry.some.open_image] at hx
  obtain ⟨t,ht,rfl⟩ := hx
  have n (i : Idx) : weight k t i ≠ 0 := by
    cases i
    · exact (l.geometry.some.positive_density ht).ne'
    exact one_ne_zero
  have eq := e t ht i j
  rw [l.ric_law ht,l.metric_law ht,l.cov_law ht,l.cov_law ht,l.one_law ht,l.one_law ht] at eq
  apply mul_left_cancel₀ (mul_ne_zero (n i) (n j))
  linear_combination eq

theorem iff_horizon : Equation Λ k ↔ Section.HorizonEquation Λ 0 k.b d β := by
  refine ⟨l.reduction,?_⟩
  intro e t ht i j
  rw [l.ric_law ht,l.metric_law ht,l.cov_law ht,l.cov_law ht,l.one_law ht,l.one_law ht,
    e _ (l.inside ht) i j]
  ring
end Link

theorem Equation.choose (e : Equation Λ k) (g : k.Geometry) (hl : Λ < 0) :
    ∃ M : Mat, M.det=1 ∧
      (∀ x ∈ Ioo 0 k.b, generator g.data (Raw.Geometry.beta k) x = M.col 0) ∧
      (∀ x ∈ Icc 0 k.b, (change M g.data).hAngular x = Mᵀ *ᵥ Raw.Geometry.beta k x) ∧
      RegularAxis 0 k.b 0 (change M g.data) (M⁻¹ *ᵥ g.left.u) ∧
      RegularAxis 0 k.b k.b (change M g.data) (M⁻¹ *ᵥ g.right.u) ∧
      RegularSphericalData 0 k.b (change M g.data) ∧
      VacuumEquations Λ 0 k.b (change M g.data) := by
  obtain ⟨A,h,gen,ang,reg,vac⟩ :=
    ((chart g).reduction e).orient g.regular g.smooth_beta hl
  exact ⟨A,h,gen,ang,axis h g.regular.determinant_zero.1 g.axis_left,
    axis h g.regular.determinant_zero.2 g.axis_right,reg,vac⟩

#print axioms chart
#print axioms Link.ric_law
#print axioms Link.iff_horizon
#print axioms Equation.choose
end PC3461.Distance
end
