import Turns.ReversalMomentExactWalk
import Turns.ReversalMomentExactEval
import Turns.ReversalPolesInputs

/-!
# The last pole after exact vanishing of p, e, b and γ

Write U = J/2 and V = q. The packed walk checks were made on an integral
representative with all matrices doubled. Its invariant coordinates agree
with the residual locus after weighting by the corresponding power of two.
This transfers every row and the contradiction to arbitrary triples,
including those that are not conjugate to that representative.
-/

noncomputable section
namespace Turns.ReversalMoment.Exact
open Walk MvPolynomial

variable {K : Type*} [Field K]

def residual (x U V : K) : Fin 9 → K :=
  ![1+x, 0, 1-x, x+U, 0, (1-x)^2/2, V, (1+2*U-x^2)/2, -V]

variable [CharZero K]

theorem doubled (x U V : K) (i : Fin 9) :
    Reversal.coords (A2 x U) (B2 V) (C2 x) i = 2 ^ Reversal.wt i * residual x U V i := by
  fin_cases i <;> simp [Reversal.coords, A2, B2, C2, Matrix.trace,
    Matrix.det_fin_two, Fin.sum_univ_two, Reversal.wt, residual] <;> ring

theorem doubled_eval (x U V : K) (n : ℕ) :
    eval₂ (Int.castRingHom K) (Reversal.coords (A2 x U) (B2 V) (C2 x)) (Reversal.T n) =
      2 ^ n * eval₂ (Int.castRingHom K) (residual x U V) (Reversal.T n) := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hw := Reversal.T_homogeneous n (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm (d _)] at hw
  simp only [doubled, mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hw]
  ring

theorem order_bounds {n : ℕ} (hn : n ∈ orders) : 1 ≤ n ∧ n ≤ 16 := by
  simp [orders] at hn
  omega

/-- Each one of the seven explicit forms evaluates to the genuine trace polynomial. -/
theorem evaluated (x U V : K) (n : ℕ) (hn : n ∈ orders) :
    eval₂ (Int.castRingHom K) (residual x U V) (Reversal.T n) = row x U V n := by
  have h := run_eq x U V n hn
  obtain ⟨h₁,h₂⟩ := order_bounds hn
  rw [run_eq_root _ _ _ _ h₁ h₂, transfer] at h
  change (walkBlock _ n Reversal.start Reversal.start 0).trace = _ at h
  rw [Reversal.rooted_eq, doubled_eval] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2:K) ≠ 0)) h

theorem no_residual_trace {x U V Q s : K} (hQ : Q ≠ 0) (hs : s ≠ 0)
    (he : ∀ n ∈ orders, eval₂ (Int.castRingHom K) (residual x U V) (Reversal.T n) =
      Q * (Pressure.z n : K) * s^n) : False :=
  no_match (x:=x) (U:=U) (V:=V) hQ hs (fun n hn => by rw [← evaluated x U V n hn, he n hn])

theorem no_residual_rows {Q : ℚ} {s x U V : K} {A B C : Mat K}
    (hQ : Q ≠ 0) (hs : s ≠ 0) (h : Reversal.Poles.Rows Q s A B C)
    (hc : Reversal.coords A B C = residual x U V) : False := by
  apply no_residual_trace (x:=x) (U:=U) (V:=V) (Q:=(Q : K)) (by exact_mod_cast hQ) hs
  intro n hn
  have he := h n (order_bounds hn).1
  rw [Reversal.Poles.ruleOf, Reversal.moment_eq, hc, mul_assoc (6 : K), mul_assoc (6 : K)] at he
  exact mul_left_cancel₀ (by norm_num : (6:K) ≠ 0) he

end Turns.ReversalMoment.Exact
