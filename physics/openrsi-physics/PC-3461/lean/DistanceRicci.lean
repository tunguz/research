import DistanceCov

/- Ricci tensor under the volume-coordinate change, computed in proper distance. -/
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

private theorem trace (i : Idx) :
    (∑ m : Idx, Γ k t m m i) =
      i.elim (deriv d.determinant (k.volume t)/(2*k.density t)) (fun _ => 0) := by
  cases i
  · exact l.trace_none ht
  · exact l.trace_some ht _

private theorem expand (i j : Idx) :
    ric k t i j = deriv (fun u => Γ k u none i j) t -
      partialD j (fun u => ∑ m : Idx, Γ k u m m i) t +
      deriv d.determinant (k.volume t)/(2*k.density t) * symbol k d t none i j -
      ∑ m : Idx, ∑ z : Idx, symbol k d t m j z * symbol k d t z m i := by
  unfold ric
  have h (m : Idx) := l.trace ht m
  have gg : ∑ z : Idx, (∑ m : Idx, Γ k t m m z) * Γ k t z i j =
      deriv d.determinant (k.volume t)/(2*k.density t) * symbol k d t none i j := by
    rw [Fintype.sum_option]
    simp only [h,Option.elim_none,Option.elim_some,zero_mul,Finset.sum_const_zero,add_zero]
    rw [l.christoffel ht]
  rw [gg,Fintype.sum_option]
  simp only [partialD,Option.elim_none,Option.elim_some,Finset.sum_const_zero,add_zero,
    l.christoffel ht]

theorem mixed (i : Fin 2) : ric k t none (some i) = 0 ∧ ric k t (some i) none = 0 := by
  have e : (fun u => Γ k u none none (some i)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [l.christoffel hu]
    rfl
  have f : (fun u => Γ k u none (some i) none) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [l.christoffel hu]
    rfl
  have v : (fun u => ∑ m : Idx, Γ k u m m (some i)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using l.trace_some hu i
  rw [l.expand ht,l.expand ht,e.deriv_eq,f.deriv_eq]
  simp only [partialD,Option.elim_none,Option.elim_some,v.deriv_eq,deriv_const]
  simp [Fintype.sum_option,symbol]

theorem radial_ricci :
    ric k t none none = k.density t^2 * d.ricciRadial (k.volume t) := by
  have hn := (l.geometry.some.positive_density ht).ne'
  have e : (fun u => Γ k u none none none) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [l.christoffel hu]
    rfl
  rw [l.expand ht,e.deriv_eq]
  simp only [partialD,Option.elim_none,(l.density_trace ht).deriv,deriv_const]
  simp only [Fintype.sum_option,symbol,Fin.sum_univ_two,mul_zero,add_zero,zero_add,
    OrbitData.ricciRadial,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,iteratedDeriv_succ,
    iteratedDeriv_zero,← l.sq_density ht]
  field_simp
  ring

theorem angular_ricci (i j : Fin 2) :
    ric k t (some i) (some j) = d.ricciAngular (k.volume t) i j := by
  have hn := (l.geometry.some.positive_density ht).ne'
  rw [l.expand ht,(l.gram_rate ht i j).deriv]
  simp only [partialD,Option.elim_some,Fintype.sum_option,symbol,Fin.sum_univ_two,mul_zero,
    add_zero,zero_add,OrbitData.ricciAngular,
    ((dif (smoothD l.regular) (l.inside ht)).fun_mul
      (gram_second l.regular (l.inside ht) i j)).deriv,← l.sq_density ht,Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [OrbitData.gramDerivative,OrbitData.gramInverse,OrbitData.gram] <;>
    field_simp <;> ring
end Link

#print axioms Link.mixed
#print axioms Link.radial_ricci
#print axioms Link.angular_ricci
end PC3461.Distance
end
