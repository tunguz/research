import Turns.ReversalMomentResidueHomogeneous
import Turns.ReversalMomentResidueGauss
import Turns.ReversalMomentAxisLaurentEdge

/-! # Isolating the first two weights of a principal coefficient

Each marker degree has finitely many weights. The integral bound applies
to the combined logarithm, including the factor 1/3. We vary the common
weight parameter over the closed unit ball and then use the nonarchimedean
Gauss lemma to recover the bound on every individual weight.
-/
noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Reversal.Poles
open scoped Polynomial LaurentPolynomial

section Algebra
variable {K : Type*} [Field K] [CharZero K]

def row (x j q p e g b : K) (m k : ℕ) : K[X] :=
  weightPoly k (coeff m (logOf (symbol x j q p e g b)))

theorem eval_row (x j q p e g b : K) (m k : ℕ) (z : K) (hz : z ≠ 0) :
    (row x j q p e g b m k).eval z =
      (raw x j q (z^2*p) (z^2*e) (z^2*g) (z*b) m).coeff (-(k:ℤ)) := by
  rw [row,eval_weightPoly _ _ (log_support _ _ _ _ _ _ _ _) _ hz, twist_log,
    raw,mul_C_coeff]
  rfl

theorem row_low (x j q p e g b : K) (m k n : ℕ) (hk : 0 < k) (hn : n ≤ k) :
    (row x j q p e g b m k).coeff n = 0 := by
  rw [row,weightPoly,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Polynomial.coeff_monomial,Finsupp.single_apply]
  split
  · rename_i h
    simp only [atPole,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    apply mul_eq_zero_of_right
    by_contra h0
    obtain ⟨hc,hd⟩ := support hk hi h0
    omega
  · rfl
end Algebra

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    {x j q p e g b : K} {m k : ℕ}

omit [IsAlgClosed K] in
theorem eval_row_int (x j q : K) (p e g b : integers K)
    (m k : ℕ) (z : integers K) (hz : (z:K) ≠ 0) :
    (row x j q (p:K) e g b m k).eval (z:K) =
    (raw x j q (↑(z^2*p)) (↑(z^2*e)) (↑(z^2*g)) (↑(z*b)) m).coeff (-(k:ℤ)) := by
  have h (u : integers K) : ((z^2*u : integers K):K) = (z:K)^2*(u:K) := by
    rw [← ValuationSubring.subtype_apply,map_mul,map_pow]
    rfl
  have hb : ((z*b : integers K):K) = (z:K)*(b:K) := rfl
  rw [h,h,h,hb]
  exact eval_row _ _ _ _ _ _ _ _ _ _ hz

theorem row_integral (h3 : ‖(3:K)‖ < 1) (x j q p e g b : integers K)
    (m k : ℕ) (hk : ¬ 3 ∣ k) (n : ℕ) :
    ‖(row (x:K) j q p e g b m k).coeff n‖ ≤ 1 := by
  apply gauss_ne
  intro z hz
  rw [eval_row_int _ _ _ _ _ _ _ _ _ _ hz]
  exact raw_integral (K:=K) h3 x j q (z^2*p) (z^2*e) (z^2*g) (z*b) m k hk

theorem row_diff (h3 : ‖(3:K)‖ < 1) (x j q p e g b : integers K)
    (m k : ℕ) (hk : ¬ 3 ∣ k)
    (hx : ‖(x:K)‖ < 1) (hj : ‖(j:K)‖ < 1) (hq : ‖(q:K)‖ < 1) (n : ℕ) :
    ‖(row (x:K) j q p e g b m k).coeff n - (row 0 0 0 (p:K) e g b m k).coeff n‖ < 1 := by
  rw [← Polynomial.coeff_sub]
  apply gauss_lt_ne
  intro z hz
  rw [Polynomial.eval_sub,eval_row_int _ _ _ _ _ _ _ _ _ _ hz,eval_row_int _ _ _ _ _ _ _ _ _ _ hz]
  exact raw_diff (K:=K) h3 x j q (z^2*p) (z^2*e) (z^2*g) (z*b) m k hk hx hj hq

