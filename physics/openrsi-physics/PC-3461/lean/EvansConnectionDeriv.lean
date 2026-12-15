import EvansConnection
import EvansChartPath

/-! Differentiate the inverse and the Christoffel symbols in each
coordinate. Invertibility is needed only at the point of evaluation. -/
open Matrix Finset Filter Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace PC3461.Evans.Symbol

theorem inverse_symm (A : Square) (h : ∀ i j, A i j = A j i) (i j : Idx) :
    Ring.inverse A i j = Ring.inverse A j i := by
  have he : Aᵀ = A := by ext a b; exact h b a
  rw [← Matrix.nonsing_inv_eq_ringInverse,← Matrix.transpose_apply A⁻¹ j i,
    Matrix.transpose_nonsing_inv,he]

theorem path_symm (b : Side) (s : Rate) (a : Amplitude) (τ : ℝ) (p : Domain) (ε : ℝ) :
    ((response b s a τ p).path ε).Symm :=
  ⟨inverse_symm _ (path_g_symm b s a τ p ε),path_d_symm b s a τ p ε,
    path_dd_symm b s a τ p ε,path_dd_comm b s a τ p ε⟩

theorem matrix_deriv {G : ℝ → Field ℝ} {D : Field ℝ}
    (h : ∀ i j, HasDerivAt (fun z => G z i j) (D i j) 0) :
    HasDerivAt (fun z => (Matrix.of (G z) : Square)) (Matrix.of D) 0 := by
  have h' : HasDerivAt G D 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  let F : Field ℝ →L[ℝ] Square := (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  exact F.hasFDerivAt.comp_hasDerivAt (0:ℝ) h'

theorem inverse_matrix_deriv {G : ℝ → Square} {D : Square}
    (hu : IsUnit (G 0)) (h : HasDerivAt G D 0) :
    let B := Ring.inverse (G 0)
    HasDerivAt (fun z => Ring.inverse (G z)) (-(B * (D * B))) 0 := by
  have hx := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt (0:ℝ) h
  have hb : Ring.inverse (G 0) = ↑hu.unit⁻¹ := Ring.inverse_unit hu.unit
  dsimp only
  rw [hb,← Matrix.mul_assoc]
  exact hx

namespace Tensor
variable {U : ℝ → Tensor ℝ} {T : Tensor ℝ} {k : Idx}

theorem inv_deriv (h0 : U 0 = T)
    (hu : IsUnit (Matrix.of T.g : Square))
    (hi : ∀ z, (U z).inv = (Ring.inverse (Matrix.of (U z).g : Square)))
    (hg : ∀ i j, HasDerivAt (fun z => (U z).g i j) (T.d k i j) 0)
    (i j : Idx) :
    HasDerivAt (fun z => (U z).inv i j)
      (-(∑ a, T.inv i a * ∑ l, T.d k a l * T.inv l j)) 0 := by
  let G := fun z => (Matrix.of (U z).g : Square)
  have hG : HasDerivAt G (Matrix.of (T.d k)) 0 := matrix_deriv hg
  have h := inverse_matrix_deriv (by dsimp [G]; rw [h0]; exact hu) hG
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have he := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have hB : T.inv = Ring.inverse (G 0) := h0 ▸ hi 0
  simp only [hi,hB]
  refine he.congr_deriv ?_
  change (-(Ring.inverse (G 0) * (Matrix.of (T.d k) * Ring.inverse (G 0)))) i j = _
  simp only [Matrix.neg_apply,Matrix.mul_apply,Matrix.of_apply]

theorem gamma_deriv (h0 : U 0 = T)
    (hu : IsUnit (Matrix.of T.g : Square))
    (hi : ∀ z, (U z).inv = (Ring.inverse (Matrix.of (U z).g : Square)))
    (hg : ∀ i j, HasDerivAt (fun z => (U z).g i j) (T.d k i j) 0)
    (hd : ∀ l i j, HasDerivAt (fun z => (U z).d l i j) (T.dd k l i j) 0)
    (i j l : Idx) :
    HasDerivAt (fun z => (U z).gamma i j l) (T.gammaD k i j l) 0 := by
  have hl (a : Idx) : HasDerivAt (fun z => (U z).lower a j l) (T.lowerD k a j l) 0 :=
    (((hd j a l).add (hd l a j)).sub (hd a j l)).const_mul _
  have h (a : Idx) (_ : a ∈ univ) := (inv_deriv h0 hu hi hg i a).fun_mul (hl a)
  have he := HasDerivAt.fun_sum h
  simp only [h0] at he
  rw [show (fun z => (U z).gamma i j l) =
      (fun z => ∑ a, (U z).inv i a * (U z).lower a j l) by
        funext z; exact add5_real (fun a => (U z).inv i a * (U z).lower a j l)]
  refine he.congr_deriv ?_
  simp only [gammaD,adjusted,mul_sub,sum_sub_distrib,sum_add_distrib,
    neg_mul,sum_neg_distrib]
  rw [add_comm,← sub_eq_add_neg]
  congr 1
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [gamma,up,add5_real,lower,mul_sum,mul_assoc]

end Tensor
#print axioms path_symm
#print axioms Tensor.inv_deriv
#print axioms Tensor.gamma_deriv
end PC3461.Evans.Symbol
