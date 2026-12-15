import EvansEinsteinVelocity

/-! Separate the two radial blocks. The configuration block keeps the
intrinsic four-dimensional Ricci variation J explicit. The velocity
block is evaluated in rational functions of the Kerr radius y. -/

open Matrix
open scoped Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace PC3461.Evans.Einstein

def Wdot (y : ℝ) : M :=
  (-(35*y)/(X y)^2) • e 0 0 +
    (11760*(2*X y*(5*y)*(Z y)^2 - (X y)^2*2*Z y*(250*y^2+350*y))/(Z y)^4) • e 1 0

def moveDot (y : ℝ) (H : M) : M :=
  (Wdot y)ᵀ * H + H * Wdot y + ((y*x y - y*y)/(x y)^2) • H

def curvature (y : ℝ) (H : M) : M := moveDot y H + move y (move y H)

theorem W_form (y : ℝ) : W y =
    (7 / X y) • e 0 0 + (11760*(X y)^2/(Z y)^2) • e 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W, e]

variable {f : ℝ → ℝ} {r : ℝ}

theorem W_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r) :
    HasDerivAt (fun t => W (f t)) (Wdot (f r)) r := by
  obtain ⟨_,_,_,hX,_,hZ,_⟩ := positive hy
  have h₁ : HasDerivAt (fun t => X (f t)) (5*f r) r := (hf.const_mul 5).add_const 7
  have h₂ : HasDerivAt (fun t => Z (f t)) (250*(f r)^2 + 350*f r) r := by
    exact ((((hf.pow 2).const_mul 125).add (hf.const_mul 350)).add_const 1176).congr_deriv (by ring)
  have ha := (hasDerivAt_const r (7:ℝ)).div h₁ hX.ne'
  have hb := ((h₁.pow 2).const_mul 11760).div (h₂.pow 2) (pow_ne_zero 2 hZ.ne')
  simp only [W_form]
  refine ((ha.smul_const (e 0 0)).add (hb.smul_const (e 1 0))).congr_deriv ?_
  unfold Wdot
  simp only [Pi.pow_apply]
  congr 2 <;> ring

theorem move_deriv (hf : HasDerivAt f (f r) r) (hy : 0 < f r)
    {m : ℝ → M} {P : M} (hp : HasDerivAt m P r) :
    HasDerivAt (fun t => move (f t) (m t))
      (moveDot (f r) (m r) + move (f r) P) r := by
  have h := W_deriv hf hy
  have ht : HasDerivAt (fun t => (W (f t))ᵀ) (Wdot (f r))ᵀ r :=
    (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap).hasFDerivAt.comp_hasDerivAt r h
  have dx : HasDerivAt (fun t => x (f t)) (f r) r := hf.add_const (7/5)
  have he := hf.div dx (positive hy).1.ne'
  refine (((ht.fun_mul hp).add (hp.fun_mul h)).add (he.smul hp)).congr_deriv ?_
  simp only [move, moveDot, Pi.div_apply]
  module

theorem move_add (y : ℝ) (P H : M) : move y (P+H) = move y P + move y H := by
  simp only [move, Matrix.mul_add, Matrix.add_mul, smul_add]
  module

/-- The radial derivative of the coordinate velocity, in the moving frame. -/
theorem coord_second (hf : HasDerivAt f (f r) r) (hy : 0 < f r) (μ : ℝ)
    {m p : ℝ → M} {Q : M} (hm : HasDerivAt m (p r) r) (hp : HasDerivAt p Q r) :
    HasDerivAt (fun t => coord (f t) μ (p t + move (f t) (m t)))
      (coord (f r) μ (Q + curvature (f r) (m r) + (2:ℝ) • move (f r) (p r))) r := by
  refine (coord_deriv hf hy μ (hp.add (move_deriv hf hy hm))).congr_deriv ?_
  simp only [Pi.add_apply, move_add]
  congr 1
  unfold curvature
  module

/-- This is the configuration contribution, with J = δRic[γ] in normalized
slice coordinates and R the unperturbed intrinsic Ricci tensor. -/
def configuration (y : ℝ) (R H J : M) : Components :=
  read (evolution (lapse y) (ell y) (metric y 1) (inverse y) (dot y) R H (move y H) J -
    curvature y H)

theorem read_add (K L : M) : read (K + L) = read K + read L := by
  funext i
  fin_cases i <;> simp [read] <;> ring

/-- Once the tangential evolution is expressed in the ten amplitudes,
the coefficient multiplying p is the explicit table, for all y>0 and any
intrinsic curvature data. No constraint or frequency hypothesis enters. -/
theorem radial_equation {y : ℝ} (hy : 0 < y) (R H J : M) (p q : Components)
    (h : mat q + curvature y H + (2:ℝ) • move y (mat p) =
      evolution (lapse y) (ell y) (metric y 1) (inverse y) (dot y) R H
        (mat p + move y H) J) :
    q = configuration y R H J + velocityTable y p := by
  have he := evolution_increment hy R H (move y H) J (mat p)
  rw [add_comm (move y H), ← h] at he
  apply (read_mat q).symm.trans
  rw [← velocity_table hy p, ← he, configuration, ← read_add]
  congr 1
  module

def denominator (y : ℝ) := y^2 * (X y)^5 * (A y)^2 * (Z y)^4

theorem denominator_pos {y : ℝ} (hy : 0 < y) : 0 < denominator y := by
  unfold denominator
  obtain ⟨_,_,_,hX,hA,hZ,_⟩ := positive hy
  positivity

#print axioms W_deriv
#print axioms move_deriv
#print axioms coord_second
#print axioms radial_equation
#print axioms denominator_pos
end PC3461.Evans.Einstein
