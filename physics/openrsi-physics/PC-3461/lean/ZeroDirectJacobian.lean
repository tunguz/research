import ZeroDirectReturn

/- Differentiate the four scalar terminal-cap equations with t fixed.
The right-hand sides use −log t as independent time variable. -/
set_option autoImplicit false
noncomputable section
namespace PC3461.Projection.Zero.Direct

def fG (t G a : ℝ) := -t*a/H t G
def fa (t G a d : ℝ) := -t*(C G*a+d)/H t G
def fd (t G d h : ℝ) := -t*L G h*d/H t G
def fh (t G h : ℝ) := (10 + 3*h - t*C G*h + t*G*h*h)/H t G

variable {G a d h : ℝ → ℝ} {u t X Y Z W : ℝ}

set_option maxHeartbeats 2000000 in
theorem jacobian (b : Box t (G u) (a u) (d u) (h u))
    (dx : HasDerivAt G X u) (dy : HasDerivAt a Y u)
    (dz : HasDerivAt d Z u) (dw : HasDerivAt h W u) :
    HasDerivAt (fun p => fG t (G p) (a p)) (rx t (G u) (a u) X Y) u ∧
    HasDerivAt (fun p => fa t (G p) (a p) (d p)) (ry t (G u) (a u) (d u) X Y Z) u ∧
    HasDerivAt (fun p => fd t (G p) (d p) (h p)) (rz t (G u) (d u) (h u) X Z W) u ∧
    HasDerivAt (fun p => fh t (G p) (h p)) (rw₀ t (G u) (h u) X W) u := by
  have dc : HasDerivAt (fun p => C (G p)) (6*X) u := (dx.const_mul 6).sub_const 2
  have de : HasDerivAt (fun p => H t (G p)) (-12*t*X) u := by
    refine ((((dc.const_mul 2).mul_const t).const_sub 1)).congr_deriv ?_
    ring
  have dl := (dc.const_mul 2).fun_add (dx.fun_mul dw)
  have hp : H t (G u) ≠ 0 := ne_of_gt (by linarith only [b.H_lower])
  refine ⟨?_,?_,?_,?_⟩
  · refine ((dy.const_mul (-t)).fun_div de hp).congr_deriv ?_
    unfold rx
    field_simp
    ring
  · refine (((((dc.fun_mul dy).fun_add dz).const_mul (-t)).fun_div de hp)).congr_deriv ?_
    unfold ry
    field_simp
    ring
  · refine ((((dl.const_mul (-t)).fun_mul dz).fun_div de hp)).congr_deriv ?_
    unfold rz L
    field_simp
    ring
  · have num := ((((dw.const_mul 3).const_add 10).fun_sub ((dc.const_mul t).fun_mul dw)).fun_add
      (((dx.const_mul t).fun_mul dw).fun_mul dw))
    refine (num.fun_div de hp).congr_deriv ?_
    unfold rw₀ alpha beta
    field_simp
    unfold H C
    ring

#print axioms jacobian
end PC3461.Projection.Zero.Direct
