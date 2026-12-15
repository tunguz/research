import EvansChartWeights

/-! Coordinate derivatives of the physical perturbation. The frequency
used in the radial equations is λ = w σ. No separation assumption is
needed to compute these first and second derivatives of the ansatz. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Finset Set Matrix
noncomputable section
namespace PC3461.Evans.Symbol

variable (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain)

theorem Q_deriv (hp : p.r ∈ radialInterior b) (h : Fin 10) (k : Idx) :
    HasDerivAt (fun z => Q b s a (slide p k z) h) (axis 4 k * dQ b s a p h) 0 := by
  have hd : HasDerivAt (fun y => physicalSum b s a y (Fin.castAdd 10 h)) (dQ b s a p h)
      (slide p k 0).r := by
    rw [slide_zero]
    exact physicalSum_first b s a hp h
  exact hd.scomp 0 (slide_r p k)

theorem dQ_deriv (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (h : Fin 10) (k : Idx) :
    HasDerivAt (fun z => dQ b s a (slide p k z) h) (axis 4 k * ddQ b s a p h) 0 := by
  have hd : HasDerivAt (fun y => physicalSum b s a y (Fin.natAdd 10 h) / y) (ddQ b s a p h)
      (slide p k 0).r := by
    rw [slide_zero,ddQ,hw]
    exact physicalSum_second b s a hp h
  exact hd.scomp 0 (slide_r p k)

theorem exp_slide (k : Idx) :
    HasDerivAt (fun z => Real.exp (w s * advance τ k z))
      (Real.exp (w s * τ) * (w s * axis 0 k)) 0 := by
  simpa only [advance_zero] using (((advance_deriv τ k).const_mul (w s)).exp)

theorem slope_deriv (f : Function2) (k l : Idx) :
    HasDerivAt (fun z => slope (slide p k z) l f)
      (axis 0 l * p.w * (diff f k).val p + (second f k l).val p) 0 := by
  simp only [slope,slide_w]
  exact ((chart_deriv f p k).const_mul (axis 0 l * p.w)).add (chart_second f p k l)

theorem W_deriv (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (i j k : Idx) :
    HasDerivAt (fun z => W b s a (advance τ k z) (slide p k z) (fun t => (top i j t).v))
      (W b s a τ p (fun t => velocity i j t k)) 0 := by
  simp only [W_value,W_first,mul_sum]
  apply HasDerivAt.fun_sum
  intro h _
  apply ((exp_slide s τ k).mul ((chart_deriv (orient i j h) p k).mul
    (Q_deriv b s a p hp h k))).congr_deriv
  simp only [Pi.mul_apply,advance_zero,slide_zero,slope,hw]
  ring

theorem W_second (hp : p.r ∈ radialInterior b) (hw : p.w = w s) (i j k l : Idx) :
    HasDerivAt (fun z => W b s a (advance τ k z) (slide p k z) (fun t => velocity i j t l))
      (W b s a τ p (fun t => hessian i j t k l)) 0 := by
  simp only [W_first,W_next,mul_sum]
  apply HasDerivAt.fun_sum
  intro h _
  have hL := (slope_deriv p (orient i j h) k l).mul (Q_deriv b s a p hp h k)
  have hR := ((chart_deriv (orient i j h) p k).const_mul (axis 4 l)).mul
    (dQ_deriv b s a p hp hw h k)
  apply ((exp_slide s τ k).mul (hL.add hR)).congr_deriv
  simp only [Pi.mul_apply,Pi.add_apply,advance_zero,slide_zero,curve,slope,hw]
  ring

theorem W_tangent (i j : Fin 4) :
    let L := Geometry.coframe (p.r/(p.r+7/5)) p.m
    W b s a τ p (fun t => (top i.castSucc j.castSucc t).v) =
      Real.exp (w s * τ) * ((p.r+7/5) *
        (Lᵀ * Geometry.amplitudes p.m (Q b s a p) * L) i j) := by
  rw [W_value,orient_tangent]

theorem W_radial (i : Idx) : W b s a τ p (fun t => (top i 4 t).v) = 0 := by
  simp [W_value,orient_radial]

#print axioms Q_deriv
#print axioms dQ_deriv
#print axioms W_deriv
#print axioms W_second
#print axioms W_tangent
#print axioms W_radial
end PC3461.Evans.Symbol
