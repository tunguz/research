import EvansEinsteinEquivalence

/-! Write the angular perturbation as a quadratic form in a moving frame.
Its only apparently singular term is the round metric on the base. -/
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
noncomputable section
namespace PC3461.Evans.Symbol.Polar

def shape (q : Fin 10 → ℝ) (m A B C D R : ℝ) :=
  ((3*m^2-1)/2) * (q 0*A^2 + 2*q 1*A*B + q 4*B^2 + q 7*R) +
  6*m * (q 2*A*C + q 3*A*D + q 5*B*C + q 6*B*D) +
  (3/2) * (q 8*(C^2-D^2) + 2*q 9*C*D)

theorem ampl (m : ℝ) (q : Fin 10 → ℝ) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (Geometry.amplitudes m q *ᵥ v) =
      shape q m (v 0) (v 1) (v 2) ((1-m^2)*v 3) ((v 2)^2/(1-m^2)+(1-m^2)*(v 3)^2) := by
  norm_num [Geometry.amplitudes,shape,dotProduct,mulVec,Fin.sum_univ_succ,div_eq_mul_inv]
  ring

def spatial (h : Matrix Idx Idx ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => h i.castSucc j.castSucc

theorem radial_zero (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain) (i : Idx) :
    harmonicField u Q τ p i 4 = 0 ∧ harmonicField u Q τ p 4 i = 0 := by
  simp [harmonicField,driver,orient_symm 4 i,orient_radial]

theorem moving (u : ℝ) (Q : ℝ → Fin 10 → ℝ) (τ : ℝ) (p : Domain) (v : Fin 4 → ℝ) :
    let t := p.r/(p.r+7/5)
    v ⬝ᵥ (spatial (harmonicField u Q τ p) *ᵥ v) =
      (Real.exp (u*τ) * (p.r+7/5)) *
      shape (Q p.r) p.m (t*v 0)
        (Geometry.cross t / fibre t * v 0 + v 1 + p.m/2*v 3)
        (v 2) ((1-p.m^2)*v 3) ((v 2)^2/(1-p.m^2)+(1-p.m^2)*(v 3)^2) := by
  intro t
  let L := Geometry.coframe t p.m
  have he : spatial (harmonicField u Q τ p) =
      (Real.exp (u*τ) * (p.r+7/5)) • (Lᵀ * Geometry.amplitudes p.m (Q p.r) * L) := by
    ext i j
    simp only [spatial,harmonicField,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,driver]
    rw [orient_tangent,← mul_assoc]
  rw [he,smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose,ampl]
  norm_num [L,Geometry.coframe,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

#print axioms radial_zero
#print axioms moving
end PC3461.Evans.Symbol.Polar
