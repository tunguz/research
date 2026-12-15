import EvansDefect

/-! In an arbitrary radial profile the additional second derivative
changes only the radial-radial part of the metric Hessian. Trace the
result through the full coordinate curvature before differentiating. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans.Symbol

def Tensor.bump (T : Tensor ℝ) (b e : ℝ) (D : Field ℝ) : Tensor ℝ :=
  { T with dd := fun k l i j => T.dd k l i j + b * (e * (axis 4 k * axis 4 l * D i j)) }

theorem Tensor.bump_symm {T : Tensor ℝ} (hs : T.Symm)
    (b e : ℝ) {D : Field ℝ} (hd : ∀ i j, D i j = D j i) :
    (T.bump b e D).Symm := by
  refine ⟨hs.inverse,hs.first,?_,?_⟩
  · intro k l i j
    simp only [bump,hs.last k l i j,hd i j]
  · intro k l i j
    simp only [bump,hs.swap k l i j,mul_comm (axis 4 k) (axis 4 l)]

theorem Tensor.bump_vacuum (T : Tensor ℝ) (b e : ℝ) (D : Field ℝ) (i j : Idx) :
    (T.bump b e D).vacuum (1/2) 4 i j = T.vacuum (1/2) 4 i j +
      b * (e * principal D T.inv i j) := by
  have hz (a c : Idx) :
      (T.bump b e D).riemann (1/2) a i c j = T.riemann (1/2) a i c j +
      b * (e * ((1/2) * (axis 4 i * axis 4 c * D a j + axis 4 a * axis 4 j * D i c -
        axis 4 i * axis 4 j * D a c - axis 4 a * axis 4 c * D i j))) := by
    have hl : (T.bump b e D).low (1/2) = T.low (1/2) := rfl
    have hu : (T.bump b e D).up (1/2) = T.up (1/2) := rfl
    simp only [riemann,hl,hu]
    simp only [bump]
    ring
  have hv : (T.bump b e D).inv = T.inv := rfl
  have hg : (T.bump b e D).g = T.g := rfl
  simp only [vacuum,hz,hv,hg,add5_real,mul_add,sum_add_distrib,principal,mul_sum]
  rw [add_right_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def Response.perturbed (R : Response) (E : Fin 10 → ℝ) (ε : ℝ) :=
  (R.path ε).bump ε R.e (driver R.p E)

def Response.offEquation (R : Response) (E : Fin 10 → ℝ) (i j : Idx) (ε : ℝ) :=
  (R.perturbed E ε).vacuum (1/2) 4 i j

theorem Response.principal_diff (R : Response) (D : Field ℝ) (i j : Idx) :
    DifferentiableAt ℝ (fun ε => principal D (R.path ε).inv i j) 0 := by
  unfold principal
  apply DifferentiableAt.const_mul
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun c _ => ?_
  let L := (Matrix.entryLinearMap ℝ ℝ a c).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt 0 R.inverse_deriv).differentiableAt.mul_const _

theorem off_residual (R : Response) (E : Fin 10 → ℝ) (i j : Idx) :
    HasDerivAt (R.offEquation E i j)
      (R.e * ((∑ k, (constraintForm i j k).val R.p *
        ((constraintMatrix R.p.r R.p.w) *ᵥ R.J) k) +
        principal (driver R.p E) (inverse R.p) i j)) 0 := by
  have hi : (R.path 0).inv = inverse R.p := by
    change (fun i j => Ring.inverse (R.pencil 0) i j) = _
    rw [R.inverse_zero]
  have he := (full_residual R i j).add ((hasDerivAt_id' (0:ℝ)).mul
    ((R.principal_diff (driver R.p E) i j).hasDerivAt.const_mul R.e))
  have hf : (R.offEquation E i j) = fun ε => R.equation i j ε +
      ε * (R.e * principal (driver R.p E) (R.path ε).inv i j) :=
    funext fun _ => Tensor.bump_vacuum _ _ _ _ _ _
  rw [hf]
  apply he.congr_deriv
  simp only [hi,one_mul,zero_mul,add_zero,mul_add]

#print axioms Tensor.bump_vacuum
#print axioms off_residual
end PC3461.Evans.Symbol
