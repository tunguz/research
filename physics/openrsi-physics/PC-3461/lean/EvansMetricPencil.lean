import EvansDifferentiate

/-! The inverse in the curvature formula is the actual inverse of
g + ε h. Its derivative at the background is −g⁻¹ h g⁻¹. -/
open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PC3461.Evans.Symbol

abbrev Square := Matrix Idx Idx ℝ

def background (p : Domain) : Square := Matrix.of fun i j => (met i j).v.val p
def inverse (p : Domain) : Square := Matrix.of fun i j => (metInv i j).val p

def metricUnit (p : Domain) : Squareˣ where
  val := background p
  inv := inverse p
  val_inv := by ext i j; rw [mul_apply,one_apply]; exact metInv_right p i j
  inv_val := by ext i j; rw [mul_apply,one_apply]; exact metInv_left p i j

namespace Response

def field (R : Response) : Square :=
  Matrix.of fun i j => R.weigh (fun t => (top i j t).v)

def pencil (R : Response) (ε : ℝ) : Square := background R.p + ε • R.field

theorem pencil_zero (R : Response) : R.pencil 0 = background R.p := by simp [pencil]

theorem pencil_deriv (R : Response) : HasDerivAt R.pencil R.field 0 := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' (0:ℝ)).smul_const R.field).const_add (background R.p))

theorem pencil_unit (R : Response) : ∀ᶠ ε in 𝓝 (0:ℝ), IsUnit (R.pencil ε) := by
  change R.pencil ⁻¹' {x | IsUnit x} ∈ 𝓝 0
  apply R.pencil_deriv.continuousAt.preimage_mem_nhds
  rw [pencil_zero]
  exact Units.nhds (metricUnit R.p)

theorem inverse_zero (R : Response) : Ring.inverse (R.pencil 0) = inverse R.p := by
  rw [pencil_zero]
  exact Ring.inverse_unit (metricUnit R.p)

theorem inverse_deriv (R : Response) :
    HasDerivAt (fun ε => Ring.inverse (R.pencil ε)) (-(inverse R.p * R.field * inverse R.p)) 0 := by
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ Square (inverse R.p) (inverse R.p))) (R.pencil 0) := by
    rw [pencil_zero]
    exact hasFDerivAt_ringInverse (metricUnit R.p)
  exact hi.comp_hasDerivAt (0:ℝ) R.pencil_deriv

theorem weigh_sum (R : Response) (f : Dir → Idx → Scalar) :
    R.weigh (fun t => add5 (f t)) = ∑ k, R.weigh (fun t => f t k) := by
  unfold weigh add5
  simp only [Scalar.val_add,add_mul,sum_add_distrib,mul_add]
  rw [← add5_real]
  rfl

theorem weigh_left (R : Response) (g : Scalar) (f : Dir → Scalar) :
    R.weigh (fun t => g * f t) = g.val R.p * R.weigh f := by
  unfold weigh
  simp only [Scalar.val_mul,mul_assoc,← mul_sum]
  rw [mul_left_comm]

theorem weigh_right (R : Response) (g : Scalar) (f : Dir → Scalar) :
    R.weigh (fun t => f t * g) = R.weigh f * g.val R.p := by
  unfold weigh
  simp only [Scalar.val_mul,mul_assoc, mul_comm (g.val R.p),sum_mul,mul_sum]

theorem weigh_inverse (R : Response) (i j : Idx) :
    R.weigh (fun t => inverseChange t i j) =
      (-(inverse R.p * R.field * inverse R.p)) i j := by
  rw [Matrix.mul_assoc,neg_apply,Matrix.mul_apply]
  have hn (f : Dir → Scalar) : R.weigh (fun t => -f t) = -R.weigh f := by
    simp [weigh]
  unfold inverseChange
  rw [hn,weigh_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [weigh_left,weigh_sum,Matrix.mul_apply]
  congr 1
  exact sum_congr rfl fun l _ => R.weigh_right _ _

theorem tangent_inverse (R : Response) (i j : Idx) :
    Tangent R (fun t => (variation t).inv i j) (fun ε => Ring.inverse (R.pencil ε) i j) := by
  refine ⟨fun t => by change _ = Ring.inverse (R.pencil 0) i j; rw [inverse_zero]; rfl,?_⟩
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt 0 R.inverse_deriv
  change HasDerivAt _ (R.weigh fun t => inverseChange t i j) _
  rw [weigh_inverse]
  exact h

def path (R : Response) (ε : ℝ) : Tensor ℝ where
  g i j := R.pencil ε i j
  inv i j := Ring.inverse (R.pencil ε) i j
  d a i j := R.line (diff (met i j) a) (fun t => velocity i j t a) ε
  dd a b i j := R.line (second (met i j) a b) (fun t => hessian i j t a b) ε

theorem along (R : Response) : Along R variation R.path where
  g i j := Tangent.line R (met i j).v (fun t => (top i j t).v)
  inv := R.tangent_inverse
  d a i j := Tangent.line R (diff (met i j) a) (fun t => velocity i j t a)
  dd a b i j := Tangent.line R (second (met i j) a b) (fun t => hessian i j t a b)

def equation (R : Response) (i j : Idx) (ε : ℝ) := (R.path ε).vacuum (1/2) 4 i j

theorem equation_deriv (R : Response) (i j : Idx) :
    HasDerivAt (R.equation i j) (R.weigh fun t => (contracted t i j).change) 0 :=
  (R.along.vacuum i j).2

end Response
#print axioms Response.pencil_unit
#print axioms Response.inverse_deriv
#print axioms Response.equation_deriv
end PC3461.Evans.Symbol
