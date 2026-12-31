import Turns.ReversalMomentExactBridge
import Turns.ReversalMomentResidueTensor

/-! # Exclusion in the seven parameters of the normalized last pole -/

noncomputable section
namespace Turns.ReversalMoment.Exact
open Walk MvPolynomial
open Reversal.Poles (Rows compressed reduced)

variable {K : Type*} [Field K] [CharZero K]

theorem residual_reduced (r j q : K) (n : ℕ) :
    eval₂Hom (Int.castRingHom K) (LastPole.Tensor.point r j q 0 0 0 0) (reduced n) =
      eval₂ (Int.castRingHom K) (residual (1-2*r) j q) (Reversal.T n) := by
  rw [reduced,map_eval₂Hom]
  apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
  funext i
  fin_cases i <;> simp [Reversal.Poles.insert, LastPole.Tensor.point, residual] <;> ring

theorem no_residual_point {Q : ℚ} {s r j q : K} {A B C : Mat K}
    (hQ : Q ≠ 0) (hs : s ≠ 0) (h : Rows Q s A B C)
    (hc : compressed A B C = LastPole.Tensor.point r j q 0 0 0 0) : False := by
  apply no_residual_trace (x:=1-2*r) (U:=j) (V:=q) (Q:=(Q : K)) (by exact_mod_cast hQ) hs
  intro n hn
  rw [← residual_reduced, ← hc]
  exact h.equation n (order_bounds hn).1

theorem not_all_zero {Q : ℚ} {s r j q p e g b : K} {A B C : Mat K}
    (hQ : Q ≠ 0) (hs : s ≠ 0) (h : Rows Q s A B C)
    (hc : compressed A B C = LastPole.Tensor.point r j q p e g b) :
    ¬ (p = 0 ∧ e = 0 ∧ b = 0 ∧ g = 0) := by
  rintro ⟨rfl,rfl,rfl,rfl⟩
  exact no_residual_point hQ hs h hc

end Turns.ReversalMoment.Exact
