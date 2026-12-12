import DistanceForm

/- Connection and derivative terms under radial reparametrization. -/
open Set Matrix Filter Topology BiaxialHorizon
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PC3461.Distance
open Polar PositiveReduction Section

variable {Λ x t : ℝ} {d : OrbitData} {β : ℝ → Vec} {k : Raw}

def symbol (k : Raw) (d : OrbitData) (t : ℝ) : Idx → Idx → Idx → ℝ
  | none,some i,some j => -(d.gramDerivative (k.volume t) i j*k.density t)/2
  | some i,none,some j =>
      (d.gramInverse (k.volume t)*d.gramDerivative (k.volume t)) i j*k.density t/2
  | some i,some j,none =>
      (d.gramInverse (k.volume t)*d.gramDerivative (k.volume t)) i j*k.density t/2
  | _,_,_ => 0

def weight (k : Raw) (t : ℝ) (i : Idx) := i.elim (k.density t) (fun _ => 1)

namespace Link
variable (l : Link k d β) (ht : t ∈ Ioo 0 k.L)
include l ht

theorem christoffel (m i j : Idx) :
    Γ k t m i j = symbol k d t m i j := by
  cases m <;> cases i <;> cases j <;>
    simp [Γ,symbol,Fintype.sum_option,metric,inverse,partialD,l.inv ht,l.dgram ht]
  all_goals
    rename_i m i
    rw [Matrix.mul_apply,Fin.sum_univ_two,symmetry d _ i 0,symmetry d _ i 1]
    ring

theorem trace_none :
    ∑ m : Idx, Γ k t m m none = deriv d.determinant (k.volume t)/(2*k.density t) := by
  have h0 := (l.geometry.some.positive_density ht).ne'
  have h := Section.trace_zero l.regular (l.inside ht) none
  simp only [Section.christoffel l.regular (l.inside ht), Fintype.sum_option,Section.symbol,
    Fin.sum_univ_two,← l.sq_density ht] at h
  simp only [l.christoffel ht, Fintype.sum_option,symbol,Fin.sum_univ_two]
  linear_combination (norm := (field_simp; ring)) k.density t * h

theorem trace_some (i : Fin 2) :
    ∑ m : Idx, Γ k t m m (some i) = 0 := by
  simp [l.christoffel ht,symbol]

theorem radial_rate :
    HasDerivAt k.radial
      (deriv d.determinant (k.volume t)/2 * d.hRadial (k.volume t) +
        k.density t * (deriv d.hRadial (k.volume t) * k.density t)) t := by
  have hx := l.inside ht
  have dr : HasDerivAt d.hRadial (deriv d.hRadial (k.volume t)) (k.volume t) :=
    (((dif2 l.regular.smooth_gamma hx).neg).div (dif l.regular.smooth_gamma hx)
      (l.regular.gamma_positive _ (Ioo_subset_Icc_self hx)).ne').differentiableAt.hasDerivAt
  refine ((l.ddensity ht).fun_mul (dr.comp t (l.geometry.some.dvolume ht))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using l.radial u hu

theorem form_rate (i : Fin 2) :
    deriv (fun y => k.beta y i) t =
      deriv (fun y => β y i) (k.volume t) * k.density t := by
  refine HasDerivAt.deriv (((dif (l.smooth i) (l.inside ht)).comp t (l.geometry.some.dvolume ht)
    ).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  dsimp only [Function.comp_apply]
  rw [l.form _ (Ioo_subset_Icc_self hu)]

theorem metric_law (i j : Idx) :
    metric k t i j = weight k t i * weight k t j * Section.metric d (k.volume t) i j := by
  have hn := (l.geometry.some.positive_density ht).ne'
  cases i <;> cases j <;> simp [metric,Section.metric,weight,
    l.gram _ (Ioo_subset_Icc_self ht),← l.sq_density ht]
  field_simp

theorem inverse_law (i j : Idx) :
    inverse k t i j * (weight k t i * weight k t j) =
      Section.inverse d (k.volume t) i j := by
  cases i <;> cases j <;> simp [inverse,Section.inverse,weight,l.inv ht]
  rw [← sq,l.sq_density ht]

theorem one_law (i : Idx) : one k t i = weight k t i * Section.one d β (k.volume t) i := by
  cases i <;> simp [one,weight,Section.one,l.form _ (Ioo_subset_Icc_self ht),l.radial _ ht]
end Link

#print axioms Link.christoffel
#print axioms Link.trace_none
#print axioms Link.radial_rate
#print axioms Link.metric_law
#print axioms Link.inverse_law
#print axioms Link.one_law
end PC3461.Distance
end
