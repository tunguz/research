import SectionConnection

/- The Ricci tensor computed by contraction of the curvature in three invariant coordinates. -/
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

def ric (d : OrbitData) (x : ℝ) (i j : Idx) : ℝ :=
  (∑ k : Idx, partialD k (fun y => Γ d y k i j) x) -
    partialD j (fun y => ∑ k : Idx, Γ d y k k i) x +
    (∑ l : Idx, (∑ k : Idx, Γ d x k k l) * Γ d x l i j) -
    ∑ k : Idx, ∑ l : Idx, Γ d x k j l * Γ d x l k i

private theorem rule (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Idx) :
    ric d x i j = deriv (fun y => symbol d y none i j) x -
    ∑ k : Idx, ∑ l : Idx, symbol d x k j l * symbol d x l k i := by
  have e : (fun y => ∑ k : Idx, Γ d y k k i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using trace_zero r hy i
  have f : (fun y => Γ d y none i j) =ᶠ[𝓝 x] (fun y => symbol d y none i j) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using christoffel r hy none i j
  unfold ric
  simp only [trace_zero r hx,zero_mul,Finset.sum_const_zero,add_zero]
  have ze : partialD j (fun y => ∑ k : Idx, Γ d y k k i) x = 0 := by
    cases j <;> simp only [partialD,Option.elim_none,Option.elim_some,e.deriv_eq,deriv_const]
  rw [ze,sub_zero]
  simp only [Fintype.sum_option,partialD,Option.elim_none,Option.elim_some,
    f.deriv_eq,christoffel r hx,Finset.sum_const_zero,add_zero]

theorem ri_mixed (r : RegularSphericalData a b d) (hx : x ∈ J) (i : Fin 2) :
    ric d x none (some i) = 0 ∧ ric d x (some i) none = 0 := by
  simp [rule r hx,Fintype.sum_option,symbol]

theorem ri_angular (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Fin 2) :
    ric d x (some i) (some j) = d.ricciAngular x i j := by
  have ds (f : ℝ → ℝ) :
      deriv (fun y => -(f y)/2) x = -(deriv f x)/2 := by
    rw [deriv_div_const,deriv.fun_neg]
  rw [rule r hx]
  simp only [Fintype.sum_option,symbol,Fin.sum_univ_two,mul_zero,add_zero,zero_add]
  rw [ds (fun y => d.determinant y * d.gramDerivative y i j)]
  simp only [OrbitData.ricciAngular,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [OrbitData.gramDerivative,OrbitData.gramInverse,OrbitData.gram] <;> ring

theorem ri_radial (r : RegularSphericalData a b d) (hx : x ∈ J) :
    ric d x none none = d.ricciRadial x := by
  have h0 := (r.angular_positive x hx).2.ne'
  have de := ((dif2 (smoothD r) hx).neg.fun_div ((dif (smoothD r) hx).const_mul 2)
    (mul_ne_zero (by norm_num) h0)).deriv
  simp only [Pi.neg_apply] at de
  rw [rule r hx]
  simp only [Fintype.sum_option,symbol,Fin.sum_univ_two,mul_zero,add_zero,zero_add,
    de,OrbitData.ricciRadial,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,iteratedDeriv_succ,
    iteratedDeriv_zero]
  field_simp
  ring

#print axioms ri_mixed
#print axioms ri_angular
#print axioms ri_radial
end PC3461.Section
end
