import SectionTrace
import PolarRegular

/- Covariance of the horizon equations under a constant change of angular generators. -/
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

variable {M : Mat}

private theorem through {A : ℝ → Mat} {B : Mat} (M : Mat)
    (h : ∀ i j, HasDerivAt (fun y => A y i j) (B i j) x) (i j) :
    HasDerivAt (fun y => (Mᵀ*A y*M) i j) ((Mᵀ*B*M) i j) x := by
  have t k := (((h 0 k).const_mul (M 0 i)).fun_add ((h 1 k).const_mul (M 1 i))).mul_const (M k j)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two]
  exact (t 0).fun_add (t 1)

theorem first_transform (M : Mat) (r : RegularSphericalData a b d) (hx : x ∈ J) :
    (change M d).gramDerivative x = Mᵀ*d.gramDerivative x*M := by
  ext i j
  apply HasDerivAt.deriv
  simp only [Polar.gram]
  exact through (A:=d.gram) M (gram_deriv r hx) i j

theorem second_transform (M : Mat) (r : RegularSphericalData a b d) (hx : x ∈ J) :
    second (change M d) x = Mᵀ*second d x*M := by
  ext i j
  apply HasDerivAt.deriv
  refine (through (A:=d.gramDerivative) M (gram_second r hx) i j).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  rw [first_transform M r hy]

theorem energy_transform (h : M.det=1) (r : RegularSphericalData a b d) (hx : x ∈ J) :
    E (change M d) x = E d x := by
  have z (f : OrbitData) : E f x = (f.gramDerivative x).det := by
    simp [E,OrbitData.gramDerivative,OrbitData.gram,Matrix.det_fin_two,sq]
  rw [z,z,first_transform M r hx,det_mul,det_mul,det_transpose,h,mul_one,one_mul]

theorem radial_ricci (r : RegularSphericalData a b d) (hx : x ∈ J) :
    d.ricciRadial x = (E d x - deriv (deriv d.determinant) x) / (2*d.determinant x) := by
  have h0 := (r.angular_positive x hx).2.ne'
  unfold OrbitData.ricciRadial
  rw [det1 r hx,iteratedDeriv_succ,iteratedDeriv_one]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  simp [OrbitData.gramDerivative,OrbitData.gramInverse,OrbitData.gram,E]
  field_simp
  unfold OrbitData.determinant
  ring

theorem radial_transform (h : M.det=1) (r : RegularSphericalData a b d) (hx : x ∈ J) :
    (change M d).ricciRadial x = d.ricciRadial x := by
  rw [radial_ricci (regular h r) hx,radial_ricci r hx,determinant h,energy_transform h r hx]

def angular (d : OrbitData) (x : ℝ) : Mat := d.ricciAngular x

theorem angular_transform (h : M.det=1) (r : RegularSphericalData a b d) (hx : x ∈ J) :
    angular (change M d) x = Mᵀ * angular d x * M := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simp only [angular,Matrix.mul_apply,Fin.sum_univ_two,gram_ricci (regular h r) hx,gram_ricci r hx,
    determinant h,energy_transform h r hx,second_transform M r hx,Polar.gram]
  ring

theorem form_transform {w : Vec} (M : Mat) (r : RegularSphericalData a b d)
    (h : ∀ i, M i 0 = w i) (hx : x ∈ I) (hw : d.gram x *ᵥ w = d.gamma x • β x) :
    (change M d).hAngular x = Mᵀ *ᵥ β x := by
  have hm : (Mᵀ * d.gram x * M).col 0 = Mᵀ *ᵥ (d.gram x *ᵥ w) := by
    ext i
    simp [Matrix.col, Matrix.mul_apply, Matrix.mulVec_apply_eq_sum,Fin.sum_univ_two,h]
    ring
  rw [hw,mulVec_smul] at hm
  ext i
  have he := congrFun hm i
  have hg := (r.gamma_positive x hx).ne'
  unfold OrbitData.hAngular
  rw [Polar.gram]
  exact (div_eq_iff hg).mpr (he.trans (mul_comm _ _))

#print axioms first_transform
#print axioms second_transform
#print axioms radial_transform
#print axioms angular_transform
#print axioms form_transform
end PC3461.Section
end
