import SectionField

/- In the angularly invariant volume chart the radial direction is none and the two angular directions are some i. -/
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

abbrev Idx := Option (Fin 2)

/-- The genuine coordinate derivative of an invariant scalar. -/
def partialD (i : Idx) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  i.elim (deriv f x) (fun _ => 0)

def metric (d : OrbitData) (x : ℝ) : Idx → Idx → ℝ
  | none, none => (d.determinant x)⁻¹
  | some i,some j => d.gram x i j
  | _,_ => 0

def inverse (d : OrbitData) (x : ℝ) : Idx → Idx → ℝ
  | none, none => d.determinant x
  | some i,some j => d.gramInverse x i j
  | _,_ => 0

def one (d : OrbitData) (β : ℝ → Vec) (x : ℝ) (i : Idx) :=
  i.elim (d.hRadial x) (β x)

def Γ (d : OrbitData) (x : ℝ) (k i j : Idx) : ℝ :=
  (∑ l : Idx, inverse d x k l *
    (partialD i (fun y => metric d y j l) x + partialD j (fun y => metric d y i l) x -
     partialD l (fun y => metric d y i j) x)) / 2

def symbol (d : OrbitData) (x : ℝ) : Idx → Idx → Idx → ℝ
  | none,none,none => -deriv d.determinant x/(2*d.determinant x)
  | none,some i,some j => -(d.determinant x * d.gramDerivative x i j)/2
  | some i,none,some j => (d.gramInverse x*d.gramDerivative x) i j/2
  | some i,some j,none => (d.gramInverse x*d.gramDerivative x) i j/2
  | _,_,_ => 0

theorem inverse_mul (r : RegularSphericalData a b d) (hx : x ∈ J) (i j : Idx) :
    ∑ k : Idx, inverse d x i k * metric d x k j = if i=j then 1 else 0 := by
  have h0 := (r.angular_positive x hx).2.ne'
  cases i <;> cases j <;> simp [Fintype.sum_option,metric,inverse,h0]
  rename_i i j
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] using
    congrArg (fun m : Mat => m i j) (left_inverse r hx)

theorem symmetry (d : OrbitData) (x : ℝ) (i j : Fin 2) :
    d.gramDerivative x i j = d.gramDerivative x j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem christoffel (r : RegularSphericalData a b d) (hx : x ∈ J) (k i j : Idx) :
    Γ d x k i j = symbol d x k i j := by
  have h0 := (r.angular_positive x hx).2.ne'
  cases k <;> cases i <;> cases j <;>
    simp [Γ,symbol,Fintype.sum_option,metric,inverse,partialD,
      ((dif (smoothD r) hx).fun_inv h0).deriv]
  · field_simp
  · unfold OrbitData.gramDerivative
    exact Or.inl rfl
  · rename_i k i
    rw [Matrix.mul_apply,Fin.sum_univ_two,symmetry d x 0 i,symmetry d x 1 i]
    rfl
  · rename_i k i
    rw [Matrix.mul_apply,Fin.sum_univ_two,symmetry d x 0 i,symmetry d x 1 i]
    rfl

theorem trace_zero (r : RegularSphericalData a b d) (hx : x ∈ J) (i : Idx) :
    ∑ k : Idx, Γ d x k k i = 0 := by
  have h0 := (r.angular_positive x hx).2.ne'
  cases i <;> simp only [christoffel r hx, Fintype.sum_option, symbol,Fin.sum_univ_two]
  · rw [det1 r hx]
    simp [Matrix.mul_apply,Fin.sum_univ_two,OrbitData.gramDerivative,OrbitData.gramInverse,
      OrbitData.gram]
    field_simp
    ring
  · norm_num

#print axioms inverse_mul
#print axioms christoffel
#print axioms trace_zero
end PC3461.Section
end
