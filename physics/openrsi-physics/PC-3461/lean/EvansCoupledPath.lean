import EvansCoupled

/-! Invert the combined metric, keeping the product-rule terms from
both variations in the derivative at zero. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace PC3461.Evans.Symbol

def gaugeField (S : Response) : Square :=
  Matrix.of fun i j => S.weigh (fun t => row i j t 0 Function2.v)

def mixedMetric (R S : Response) (ε : ℝ) := R.pencil ε + ε • gaugeField S

def mixedPath (R S : Response) (ε : ℝ) : Tensor ℝ where
  g i j := mixedMetric R S ε i j
  inv i j := Ring.inverse (mixedMetric R S ε) i j
  d k i j := (R.path ε).d k i j + ε * S.weigh fun t => lineD i j t k
  dd k l i j := (R.path ε).dd k l i j + ε * S.weigh fun t => lineDD i j t k l

theorem gauge_inverse (S : Response) (i j : Idx) :
    S.weigh (fun t => lieChange t i j) =
      (-(inverse S.p * gaugeField S * inverse S.p)) i j := by
  rw [Matrix.mul_assoc,neg_apply,Matrix.mul_apply]
  have hn (f : Dir → Scalar) : S.weigh (fun t => -f t) = -S.weigh f := by
    simp [Response.weigh]
  unfold lieChange
  rw [hn,Response.weigh_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Response.weigh_left,Response.weigh_sum,Matrix.mul_apply]
  congr 1
  exact sum_congr rfl fun l _ => S.weigh_right _ _

variable (R S : Response)

theorem mixed_zero : mixedMetric R S 0 = background R.p := by
  simp [mixedMetric,Response.pencil_zero]

theorem mixed_deriv : HasDerivAt (mixedMetric R S) (R.field + gaugeField S) 0 := by
  simpa only [one_smul] using!
    (R.pencil_deriv.add ((hasDerivAt_id' (0:ℝ)).smul_const (gaugeField S)))

theorem mixed_unit : ∀ᶠ ε in 𝓝 (0:ℝ), IsUnit (mixedMetric R S ε) := by
  change mixedMetric R S ⁻¹' {x | IsUnit x} ∈ 𝓝 0
  apply (mixed_deriv R S).continuousAt.preimage_mem_nhds
  rw [mixed_zero]
  exact Units.nhds (metricUnit R.p)

theorem mixed_inv (hp : S.p = R.p) (i j : Idx) :
    Coupled R S (fun t => (variation t).inv i j)
      (fun t => (lieVariation t).inv i j) (fun ε => (mixedPath R S ε).inv i j) := by
  have hi : Ring.inverse (mixedMetric R S 0) = inverse R.p := by
    rw [mixed_zero]
    exact Ring.inverse_unit (metricUnit R.p)
  have h0 : IsUnit (mixedMetric R S 0) := by
    rw [mixed_zero]
    exact (metricUnit _).isUnit
  have hd := inverse_matrix_deriv h0 (mixed_deriv R S)
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨fun t => ?_,fun t => ?_,h.congr_deriv ?_⟩
  · change (metInv i j).val R.p = Ring.inverse (mixedMetric R S 0) i j
    rw [hi]; rfl
  · change (metInv i j).val S.p = Ring.inverse (mixedMetric R S 0) i j
    rw [hi,hp]; rfl
  · change (-(Ring.inverse (mixedMetric R S 0) *
      ((R.field + gaugeField S) * Ring.inverse (mixedMetric R S 0)))) i j =
      R.weigh (fun t => inverseChange t i j) + S.weigh (fun t => lieChange t i j)
    rw [hi,R.weigh_inverse,gauge_inverse,hp,Matrix.add_mul,Matrix.mul_add,
      neg_add,Matrix.add_apply,Matrix.mul_assoc,Matrix.mul_assoc]

theorem both_along (hp : S.p = R.p) : Combined R S (mixedPath R S) where
  g i j := Coupled.line R S hp (met i j).v (fun t => (top i j t).v)
    (fun t => row i j t 0 Function2.v)
  inv := mixed_inv R S hp
  d k i j := Coupled.line R S hp (diff (met i j) k) (fun t => velocity i j t k)
    (fun t => lineD i j t k)
  dd k l i j := Coupled.line R S hp (second (met i j) k l) (fun t => hessian i j t k l)
    (fun t => lineDD i j t k l)

theorem line_comm (i j : Idx) (t : Dir) (k l : Idx) : lineDD i j t k l = lineDD i j t l k := by
  fin_cases k <;> fin_cases l <;> rfl

theorem mixed_symm (ε : ℝ) : (mixedPath R S ε).Symm := by
  have hg (i j) : mixedMetric R S ε i j = mixedMetric R S ε j i := by
    have h : orient i j = orient j i := funext (orient_symm i j)
    simp only [mixedMetric,gaugeField,Response.pencil,Response.field,background,Matrix.add_apply,
      Matrix.smul_apply,of_apply,met_symm i j,top,h,row_symm i j]
  refine ⟨inverse_symm _ hg,?_,?_,?_⟩
  · intro k i j
    have h : orient i j = orient j i := funext (orient_symm i j)
    simp only [mixedPath,Response.path,velocity,top,bottom,met_symm i j,h,lineD,row_symm i j]
  · intro k l i j
    have h : orient i j = orient j i := funext (orient_symm i j)
    simp only [mixedPath,Response.path,hessian,velocity,acceleration,top,bottom,
      met_symm i j,h,lineDD,lineD,row_symm i j]
  · intro k l i j
    simp only [mixedPath,Response.path,second_comm _ k l,hessian_comm _ _ _ k l,line_comm _ _ _ k l]

#print axioms mixed_unit
#print axioms both_along
#print axioms mixed_symm
end PC3461.Evans.Symbol
