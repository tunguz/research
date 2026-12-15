import EvansEinsteinKerr
import Mathlib.Tactic.NoncommRing

/-! The coefficient of Q' in the solved radial equation. Adding a velocity
jet does not change the configuration, its tangential derivatives or the
intrinsic Ricci variation. Two derivatives of x Fᵀ h F add 2 move Q' to
the moving-frame acceleration, where F is the coframe matrix. -/

open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace PC3461.Evans.Einstein

def velocity (y : ℝ) (P : M) : M :=
  let V := inverse y * P
  (-(((U y * V).trace - (U y).trace * V.trace)/6)) • metric y 1 -
  (V.trace / 2) • dot y + (-2*(5*y+13)/A y) • P +
  P * U y + (U y)ᵀ * P - (2:ℝ) • move y P

theorem ham_add (n : ℝ) (B R U H P J L : M) :
    ham n B R U H (P+L) J =
      ham n B R U H P J + ((U*(B*L)).trace-U.trace*(B*L).trace)/(2*n) := by
  have h : deltaU B U H (P+L) = deltaU B U H P + B*L := by
    unfold deltaU
    rw [add_sub_right_comm, Matrix.mul_add]
  simp only [ham, h, Matrix.mul_add, Matrix.trace_add]
  ring

/-- Difference of the full solved equations at two velocities, with the
configuration, intrinsic curvature and other acceleration terms held fixed. -/
theorem evolution_increment {y : ℝ} (hy : 0 < y) (R H P J L : M) :
    evolution (lapse y) (ell y) (metric y 1) (inverse y) (dot y) R H (P+L) J -
      evolution (lapse y) (ell y) (metric y 1) (inverse y) (dot y) R H P J -
      (2:ℝ) • move y L = velocity y L := by
  have hn := (positive hy).2.2.2.2.2.2.ne'
  have he : deltaU (inverse y) (U y) H (P+L) = deltaU (inverse y) (U y) H P + inverse y*L := by
    unfold deltaU
    rw [add_sub_right_comm, Matrix.mul_add]
  have hc (q : ℝ) : 2*lapse y*(q/(2*lapse y)/6) = q/6 := by
    field_simp
  simp only [evolution, mixed_eq hy, log_factor hy, ham_add, he, velocity,
    Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [add_div, add_smul, sub_add_eq_sub_sub, smul_sub, smul_smul, hc]
  module

abbrev Components := Fin 10 → ℝ

def mat (p : Components) : M :=
  !![p 0, p 1, p 2, p 3;
    p 1, p 4, p 5, p 6;
    p 2, p 5, p 7+p 8, p 9;
    p 3, p 6, p 9, p 7-p 8]

def read (L : M) : Components :=
  ![L 0 0,L 0 1,L 0 2,L 0 3,L 1 1,L 1 2,L 1 3,
    (L 2 2 + L 3 3)/2,(L 2 2 - L 3 3)/2,L 2 3]

theorem read_mat (p : Components) : read (mat p) = p := by
  funext i
  fin_cases i <;> simp [read,mat]

/-- Factored rational representation of all ten velocity columns in
the order (time, Hopf, scalar gradients, trace and two shears). -/
def velocityTable (y : ℝ) (p : Components) : Components :=
  ![-(37500*y^4 + 388125*y^3 + 1046150*y^2 + 1491560*y + 2568384)/(6*X y*A y*Z y)*p 0
      -27440*(X y)^2/(Z y)^2*p 1
      -350*(X y)^2*(3125*y^3-83300*y^2-340060*y-428064)/(57*(Z y)^3)*p 4
      -560*X y*(625*y^2-22190*y-61152)/(57*(Z y)^2)*p 7,
    -1596/(5*X y*A y)*p 0 - (10*y+7)/X y*p 1 -17640*(X y)^2/(Z y)^2*p 4 -9408/Z y*p 7,
    -(1250*y^3+4375*y^2+4900*y+8232)/(X y*Z y)*p 2 -11760*(X y)^2/(Z y)^2*p 5,
    -(1250*y^3+4375*y^2+4900*y+8232)/(X y*Z y)*p 3 -11760*(X y)^2/(Z y)^2*p 6,
    -2527*y*Z y/(15*(X y)^4*A y)*p 0 -1064/(X y*A y)*p 1
      -(37500*y^4+258125*y^3+1244950*y^2+3631880*y+856128)/(6*X y*A y*Z y)*p 4
      -4*(3125*y^3-176400*y^2-824180*y-428064)/(15*(X y)^3*A y)*p 7,
    -3192/(5*X y*A y)*p 2
      -2*(3125*y^4+21250*y^3+99050*y^2+270480*y+107016)/(X y*A y*Z y)*p 5,
    -3192/(5*X y*A y)*p 3
      -2*(3125*y^4+21250*y^3+99050*y^2+270480*y+107016)/(X y*A y*Z y)*p 6,
    2527*y/(24*(X y)^2*A y)*p 0 +266*X y/(A y*Z y)*p 1
      -5*X y*(3125*y^3-83300*y^2-340060*y-428064)/(24*A y*(Z y)^2)*p 4
      -(150*y^2+625*y+182)/(3*X y*A y)*p 7,
    -2*(5*y+13)/A y*p 8,
    -2*(5*y+13)/A y*p 9]

theorem velocity_table {y : ℝ} (hy : 0 < y) (p : Components) :
    read (velocity y (mat p)) = velocityTable y p := by
  obtain ⟨hx,_,_,hX,hA,hZ,_⟩ := positive hy
  unfold velocity
  rw [metric_form hy]
  funext i
  fin_cases i <;>
    norm_num [read, velocityTable, U, dot, inverse, mat, move, W, I,
      Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  all_goals
    field_simp
    simp only [x, X, A, Z]
    ring

#print axioms ham_add
#print axioms evolution_increment
#print axioms read_mat
#print axioms velocity_table
end PC3461.Evans.Einstein
