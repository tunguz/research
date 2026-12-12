import DistanceConnection
import SectionCoefficient

/- Transformation of the covariant derivative, Gaussian potential and derivatives entering Ricci. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}
namespace Link
variable (l : Link k d β) (ht : t ∈ Ioo 0 k.L)
include l ht

theorem cov_law (i j : Idx) :
    cov k t i j = weight k t i * weight k t j * Section.cov d β (k.volume t) i j := by
  have hn := (l.geometry.some.positive_density ht).ne'
  have hf := l.form t (Ioo_subset_Icc_self ht)
  cases i <;> cases j <;>
    simp only [cov,Section.cov,one,Section.one,weight,partialD,Option.elim_none,Option.elim_some,
      Fintype.sum_option,Fin.sum_univ_two,l.christoffel ht,Section.christoffel l.regular (l.inside ht),
      symbol,Section.symbol,hf,l.radial t ht,(l.radial_rate ht).deriv,l.form_rate ht,
      ← l.sq_density ht] <;> field_simp <;> ring

theorem coefficient_law (Λ : ℝ) :
    coefficient Λ k t = Section.coefficient Λ d β (k.volume t) := by
  unfold coefficient Section.coefficient
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [l.one_law ht,l.one_law ht,l.cov_law ht,← l.inverse_law ht]
  ring

theorem density_trace :
    HasDerivAt (fun y => ∑ m : Idx, Γ k y m m none)
      (deriv (deriv d.determinant) (k.volume t)/2 -
       (deriv d.determinant (k.volume t))^2/(4*k.density t^2)) t := by
  have hn := (l.geometry.some.positive_density ht).ne'
  have h := (dif2 (smoothD l.regular) (l.inside ht)).comp t (l.geometry.some.dvolume ht)
  have n := mul_ne_zero (by norm_num : (2:ℝ)≠0) hn
  refine ((h.fun_div ((l.ddensity ht).const_mul 2) n).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using l.trace_none hu

theorem gram_rate (i j : Fin 2) :
    HasDerivAt (fun y => Γ k y none (some i) (some j))
      (-(second d (k.volume t) i j * k.density t^2 +
          d.gramDerivative (k.volume t) i j * deriv d.determinant (k.volume t)/2)/2) t := by
  have h := (gram_second l.regular (l.inside ht) i j).comp t (l.geometry.some.dvolume ht)
  refine ((((h.fun_mul (l.ddensity ht)).neg).div_const 2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Function.comp_apply]
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [l.christoffel hu]
    rfl
end Link

#print axioms Link.cov_law
#print axioms Link.coefficient_law
#print axioms Link.density_trace
#print axioms Link.gram_rate
end PC3461.Distance
end
