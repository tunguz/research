import Turns.ReversalTripleMatrix
import Turns.ReversalMomentExactWalk
import Turns.ReversalPolesInputs

/-!
# Evaluation on the repeated-root triple locus

The rooted walk is computed with doubled blocks. The mixed traces and the
straight and reversal determinants of this representative recover the
nine invariant coordinates after undoing the homogeneous scaling. This
step does not assume simultaneous conjugacy to the representative.
-/

noncomputable section
namespace Turns.ReversalTriple.Exact
open Walk MvPolynomial

variable {R : Type*} [CommRing R]

theorem run_eq_root (x U V : R) (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 12) :
    run x U V n = (walkBlock (transfer x U V) n (0,true) (0,true) 0).trace := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [run, Nat.succ_sub_one]
  have h (j : Bool) :
      suffix x U V j n (origin+1) 0 =
        col (walkBlock (transfer x U V) (n+1) (0,true) (0,true) 0) j := by
    rw [← ReversalMoment.Exact.suffix_first _ _ (by omega)]
    exact matrix_suffix x U V j n (origin+1) 0
  rw [h, h, Matrix.trace_fin_two]
  rfl

variable {K : Type*} [Field K]

def residual (x U V : K) : Fin 9 → K :=
  ![1+x, U, x-1, x, 0, (x-1)^2/2, x*U, (x^2-1)/2, x*U+V/2]

variable [CharZero K]

theorem doubled (x U V : K) (i : Fin 9) :
    Reversal.coords (A2 x) (B2 x U V) (C2 x) i = 2 ^ Reversal.wt i * residual x U V i := by
  fin_cases i <;> simp [Reversal.coords, A2, B2, C2, Matrix.trace,
    Matrix.det_fin_two, Fin.sum_univ_two, Reversal.wt, residual] <;> ring

theorem doubled_eval (x U V : K) (n : ℕ) :
    eval₂ (Int.castRingHom K) (Reversal.coords (A2 x) (B2 x U V) (C2 x)) (Reversal.T n) =
      2 ^ n * eval₂ (Int.castRingHom K) (residual x U V) (Reversal.T n) := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hw := Reversal.T_homogeneous n (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (d _)] at hw
  simp only [doubled, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hw]
  ring

end Turns.ReversalTriple.Exact
