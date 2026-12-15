import EvansEinsteinVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

/-! The explicit equal-spin background at s = 7/5, on y>0. The two
angular coordinates of the round base are constant along the radial
derivative. The frame matrix includes the Hopf twist μ/2. -/

open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace PC3461.Evans.Einstein

def x (y : ℝ) := y + 7/5
def a (y : ℝ) := x y + 1 + 2*(7/5)
def den (y : ℝ) := x y ^ 2 + (7/5)^2*(1+2*(7/5))
def lapse (y : ℝ) := x y / (4 * a y)
def time (y : ℝ) := -(x y * a y) / ((19/14) * den y)
def hopf (y : ℝ) := den y / x y ^ 2
def shift (y : ℝ) := (x y ^ 2 - (7/5)^2)/den y

/-- Integer polynomials appearing in the exact coefficient tables. -/
def X (y : ℝ) := 5*y+7
def A (y : ℝ) := 5*y+26
def Z (y : ℝ) := 125*y^2 + 350*y + 1176

def ell (y : ℝ) := 95*y/(2 * X y * A y)

def e (i j : I) : M := Matrix.single i j 1

def frame (y μ : ℝ) : M :=
  (y / x y) • e 0 0 + shift y • e 1 0 + (μ/2) • e 1 3 +
  e 1 1 + e 2 2 + e 3 3

def W (y : ℝ) : M :=
  !![7/X y, 0, 0, 0;
    11760*(X y)^2 / (Z y)^2, 0, 0, 0;
    0,0,0,0; 0,0,0,0]

def move (y : ℝ) (L : M) : M := (W y)ᵀ * L + L * W y + (y/x y) • L

def coord (y μ : ℝ) (L : M) : M := x y • ((frame y μ)ᵀ * L * frame y μ)

/-- Normalized metric on a radial slice. At v = 1−μ² this is the full
coframe metric, at v = 1 it is the amplitude matrix used by the solver. -/
def metric (y v : ℝ) : M :=
  time y • e 0 0 + hopf y • e 1 1 + (1/(4*v)) • e 2 2 + (v/4) • e 3 3

theorem metric_diag (y v : ℝ) :
    metric y v = diagonal ![time y,hopf y,1/(4*v),v/4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric, e]

def inverse (y : ℝ) : M := diagonal ![-19 * Z y / (70 * X y * A y), 5*(X y)^2/Z y, 4, 4]

def dot (y : ℝ) : M :=
  !![-70*(X y)*(5*y+14)*(125*y^2+350*y+4368)/(19*(Z y)^2), 2352/Z y, 0, 0;
    2352/Z y, y*(125*y^2+350*y-686)/(X y)^3, 0, 0;
    0,0, 5*y/(4*(X y)),0; 0,0,0, 5*y/(4*(X y))]

def U (y : ℝ) : M :=
  !![(5*y+14)*(125*y^2+350*y+4368)/(A y * Z y), -3192/(5*X y*A y),0,0;
    11760*(X y)^2/(Z y)^2,5*y*(125*y^2+350*y-686)/(X y * Z y),0,0;
    0,0,5*y/X y,0; 0,0,0,5*y/X y]

theorem positive {y : ℝ} (hy : 0 < y) :
    0 < x y ∧ 0 < a y ∧ 0 < den y ∧ 0 < X y ∧ 0 < A y ∧ 0 < Z y ∧ 0 < lapse y := by
  unfold lapse a den x X A Z
  exact ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity, by positivity, by positivity⟩

theorem metric_form {y : ℝ} (hy : 0 < y) :
    metric y 1 = diagonal ![-70*X y*A y/(19*Z y),Z y/(5*(X y)^2),1/4,1/4] := by
  rw [metric_diag]
  congr 1
  funext i
  obtain ⟨hx,ha,hd,hX,hA,hZ,_⟩ := positive hy
  fin_cases i <;> norm_num [time, hopf] <;> field_simp <;>
    simp only [a,den,x,X,A,Z] <;> ring

theorem inverse_eq {y : ℝ} (hy : 0 < y) : inverse y * metric y 1 = 1 := by
  rw [metric_form hy, inverse, diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  obtain ⟨_,_,_,hX,hA,hZ,_⟩ := positive hy
  fin_cases i <;> norm_num <;> field_simp

theorem mixed_eq {y : ℝ} (hy : 0 < y) : inverse y * dot y = U y := by
  obtain ⟨_,_,_,hX,hA,hZ,_⟩ := positive hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inverse, dot, U, Matrix.diagonal_mul] <;> field_simp <;> ring

theorem log_factor {y : ℝ} (hy : 0 < y) :
    ell y - (U y).trace/2 = -2*(5*y+13)/A y := by
  obtain ⟨_,_,_,hX,hA,hZ,_⟩ := positive hy
  simp [ell, Matrix.trace, U, I, Fin.sum_univ_succ]
  field_simp
  unfold X A Z
  ring

variable {f : ℝ → ℝ} {r : ℝ}

/-- f' = f is the radius law in u = log y. -/
theorem lapse_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r) :
    HasDerivAt (fun t => lapse (f t)) (2*lapse (f r)*ell (f r)) r := by
  obtain ⟨hx,ha,_,hX,hA,_,_⟩ := positive hy
  have hd := hf.add_const (7/5)
  have he := (hd.add_const 1).add_const (2*(7/5))
  refine (hd.div (he.const_mul 4) (mul_ne_zero (by norm_num) ha.ne')).congr_deriv ?_
  change (f r * (4 * a (f r)) - x (f r) * (4 * f r)) / (4 * a (f r))^2 = _
  unfold lapse ell
  field_simp
  unfold a x X A
  ring

theorem frame_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r) (μ : ℝ) :
    HasDerivAt (fun t => frame (f t) μ) (W (f r) * frame (f r) μ) r := by
  obtain ⟨hx,_,hd,hX,_,hZ,_⟩ := positive hy
  have dx : HasDerivAt (fun t => x (f t)) (f r) r := hf.add_const (7/5)
  have h₀ := hf.div dx hx.ne'
  have h₁ := ((dx.pow 2).sub_const ((7/5)^2)).div
    ((dx.pow 2).add_const ((7/5)^2*(1+2*(7/5)))) hd.ne'
  refine (((((h₀.smul_const (e 0 0)).add (h₁.smul_const (e 1 0))).add_const
    ((μ/2) • e 1 3)).add_const (e 1 1) |>.add_const (e 2 2)).add_const
    (e 3 3)).congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, W, e, Matrix.single_apply, I, Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    simp only [den] at hd
    field_simp
    simp only [X, Z, x]
    ring

/-- Differentiation in the moving frame, including the x factor. -/
theorem coord_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r)
    (μ : ℝ) {m : ℝ → M} {P : M} (hp : HasDerivAt m P r) :
    HasDerivAt (fun t => coord (f t) μ (m t))
      (coord (f r) μ (P + move (f r) (m r))) r := by
  have dx : HasDerivAt (fun t => x (f t)) (f r) r := hf.add_const (7/5)
  have dh := frame_deriv hf hy μ
  have dht : HasDerivAt (fun t => (frame (f t) μ)ᵀ) (W (f r) * frame (f r) μ)ᵀ r :=
    (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap).hasFDerivAt.comp_hasDerivAt r dh
  refine (dx.smul ((dht.fun_mul hp).fun_mul dh)).congr_deriv ?_
  have hx := (positive hy).1.ne'
  simp only [coord, move, transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, mul_div_cancel₀ _ hx]
  module

theorem metric_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r) :
    HasDerivAt (fun t => metric (f t) 1) (dot (f r) - move (f r) (metric (f r) 1)) r := by
  obtain ⟨hx,_,hd,hX,_,hZ,_⟩ := positive hy
  have dx : HasDerivAt (fun t => x (f t)) (f r) r := hf.add_const (7/5)
  have da : HasDerivAt (fun t => a (f t)) (f r) r :=
    (dx.add_const 1).add_const (2*(7/5))
  have dd : HasDerivAt (fun t => den (f t)) (2 * x (f r) * f r) r := by
    simpa only [den, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using!
      ((dx.pow 2).add_const ((7/5)^2*(1+2*(7/5))))
  have dt := ((dx.fun_mul da).neg).div (dd.const_mul (19/14)) (mul_ne_zero (by norm_num) hd.ne')
  have db := dd.div (dx.pow 2) (pow_ne_zero 2 hx.ne')
  refine ((((dt.smul_const (e 0 0)).add (db.smul_const (e 1 1))).add_const
    ((1/((4:ℝ)*1)) • e 2 2)).add_const (((1:ℝ)/4) • e 3 3)).congr_deriv ?_
  rw [metric_form hy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dot, move, W, e, Matrix.single_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  all_goals
    field_simp
    all_goals
      simp only [X, A, Z, a, den, x]
      ring

theorem metric_coord_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r) (μ : ℝ) :
    HasDerivAt (fun t => coord (f t) μ (metric (f t) 1)) (coord (f r) μ (dot (f r))) r := by
  simpa only [sub_add_cancel] using coord_deriv hf hy μ (metric_deriv hf hy)

#print axioms metric_form
#print axioms inverse_eq
#print axioms mixed_eq
#print axioms log_factor
#print axioms lapse_deriv
#print axioms frame_deriv
#print axioms coord_deriv
#print axioms metric_deriv
#print axioms metric_coord_deriv
end PC3461.Evans.Einstein
