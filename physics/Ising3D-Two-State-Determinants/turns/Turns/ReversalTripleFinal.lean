import Turns.ReversalTripleBridge
import Turns.ReversalTripleExact

/-! # The pressure rows exclude simultaneous vanishing of the three parameters -/

noncomputable section
namespace Turns.ReversalTriple.Exact
open Walk MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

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

end Turns.ReversalTriple.Exact
