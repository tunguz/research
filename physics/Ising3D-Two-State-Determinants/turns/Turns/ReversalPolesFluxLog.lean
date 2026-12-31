import Turns.ReversalPolesFluxClose
import Turns.ReversalPolesFluxDiagonal
import Turns.ReversalPolesFluxLogIdentity

/-!
# Additivity of the finite logarithm to the required precision

The grading marker is applied to the two deviations from one.
The ordinary formal logarithm identity kills the low marker powers,
and all higher powers have sufficient Laurent cost when the marker
is evaluated at one. This argument works for every truncation order.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Polynomial Finset
variable {A : Type*} [CommRing A] [Algebra ℚ A] {f g : Graded A}

private def polyLog (N : ℕ) (x : (Graded A)[X]) :=
  ∑ j ∈ range N, C (algebraMap ℚ (Graded A) (-1/((j:ℚ)+1))) * x^(j+1)

private lemma polyLog_diagonal (N : ℕ) {p : (Graded A)[X]} (hp : Diagonal p) :
    Diagonal (polyLog N p) :=
  Diagonal.sum fun j _ => (Diagonal.scalar (At.left_scalar _)).mul (hp.pow (j+1))

private lemma polyLog_eval (N : ℕ) (p : (Graded A)[X]) :
    (polyLog N p).eval 1 = logN N (1-p.eval 1) := by
  simp only [polyLog,eval_finsetSum,eval_mul,eval_pow,eval_C,logN,sub_sub_cancel]

private lemma polyLog_coeff (N : ℕ) (x y : Graded A) (n : ℕ) (hn : n < N) :
    (polyLog N (X*C x + X*C y - (X*C x)*(X*C y)) -
      (polyLog N (X*C x) + polyLog N (X*C y))).coeff n = 0 := by
  let φ : (Graded A)[X] →+* PowerSeries (Graded A) := coeToPowerSeries.ringHom
  have hC (a : Graded A) : φ (C a) = PowerSeries.C a := coe_C _
  have hX : φ X = PowerSeries.X := coe_X
  have hφ (p : (Graded A)[X]) : p.coeff n = PowerSeries.coeff n (φ p) :=
    (coeff_coe p n).symm
  rw [hφ]
  simp only [polyLog,map_sub,map_add,map_pow,map_sum,map_mul,hC,hX,
    PowerSeries.coeff_C_mul,sub_eq_zero]
  have h := coeff_log_product (PowerSeries.X * PowerSeries.C x)
    (PowerSeries.X * PowerSeries.C y) (by simp) (by simp) N n hn.le
  simpa only [map_add,mul_add,Finset.sum_add_distrib] using h

theorem logN_mul (N : ℕ) (hf : Close 1 f 1) (hg : Close 1 g 1) :
    Close (N:ℤ) (logN N (f*g)) (logN N f + logN N g) := by
  have hx : Diagonal (X*C (1-f)) := Diagonal.linear hf.symm
  have hy : Diagonal (X*C (1-g)) := Diagonal.linear hg.symm
  have h := ((polyLog_diagonal N ((hx.add hy).sub (hx.mul hy))).sub
    ((polyLog_diagonal N hx).add (polyLog_diagonal N hy))).at_eval N
      (polyLog_coeff N (1-f) (1-g))
  simp only [eval_sub,eval_add,polyLog_eval,eval_mul,eval_C,eval_X,one_mul,
    sub_sub_cancel,show 1-(1-f+(1-g)-(1-f)*(1-g))=f*g by ring] at h
  exact h

end Turns.Reversal.Straight.Flux
