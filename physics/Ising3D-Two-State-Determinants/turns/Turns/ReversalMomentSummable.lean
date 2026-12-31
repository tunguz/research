import Turns.ReversalMomentSplit

/-!
# Absolute convergence separately at the lower weight

The parameter θ bounds x, j and q. For every integral z different from
zero, evaluate the weight polynomial at θz. All seven coordinates now
have the common factor θ. Applying the Gauss lemma gives geometric decay
at each fixed weight, even when ‖θ‖ differs from the weighted scale.
-/
noncomputable section
namespace Turns.ReversalMoment
open Reversal.Poles LastPole Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {r j q p e g b : K}

omit [IsUltrametricDist K] [CharZero K] in
private theorem rescaled_coeff (f : K[X]) (t : K) (n : ℕ) :
    (f.comp (C t*X)).coeff n = t^n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n
      ring
    · simp

variable [IsAlgClosed K]

theorem row_decay (h₃ : ‖(3:K)‖ < 1) (x j q p e g b t : integers K) (ht : (t:K) ≠ 0)
    (m k n : ℕ) (hk : ¬ 3 ∣ k) :
    ‖(t:K)^n * (Cone.row ((t:K)*x) ((t:K)*j) ((t:K)*q) p e g b m k).coeff n‖ ≤
      ‖(t:K)‖^m := by
  let f := Cone.row ((t:K)*x) ((t:K)*j) ((t:K)*q) p e g b m k
  obtain ⟨z,hz,hz'⟩ := attain_ne (f.comp (C (t:K)*X))
  rw [← rescaled_coeff]
  refine (hz' n).trans ?_
  rw [eval_comp,eval_mul,eval_C,eval_X]
  unfold f
  rw [Cone.eval_row _ _ _ _ _ _ _ _ _ _ (mul_ne_zero ht hz)]
  have scalar (a : integers K) :
      ((t:K)*z)^2 * a = (t:K) * ((↑(t*z^2*a) : K)) := by
    simp only [← ValuationSubring.subtype_apply,map_mul,map_pow]
    ring
  rw [scalar,scalar,scalar,mul_assoc (t:K) (z:K) (b:K),Cone.raw_scale,Cone.mul_C_coeff,
    norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity)
    (Cone.raw_integral h₃ x j q (t*z^2*p) (t*z^2*e) (t*z^2*g) (z*b) m k hk)

theorem Scale.first_summable [CompleteSpace K] (S : Scale p e b (2*g))
    (h₃ : ‖(3:K)‖ < 1) (M : Marker (Tensor.point r j q p e g b)) (hc : Centered M)
    (k : ℕ) (hk : ¬3 ∣ k) : Summable (S.firstRow h₃ (1-2*r) j q k) := by
  obtain ⟨x',j',q',_,_,_,_,hx,hj,hq,_⟩ := M.formula hc
  let t : integers K := ⟨M.t,M.small.le⟩
  have ht : (t:K) ≠ 0 := hc.1
  let c := S.χ^(k+1) / (t:K)^(k+1)
  have hs : Summable (fun m : ℕ => (t:K)^(k+1) *
      (Cone.row ((t:K)*x') ((t:K)*j') ((t:K)*q') S.P S.E (S.half h₃) S.B m k).coeff (k+1)) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg M.t) M.small)
      (fun m => row_decay h₃ x' j' q' S.P S.E (S.half h₃) S.B t ht m k (k+1) hk)
  refine (hs.mul_left c).congr ?_
  intro m
  rw [← mul_assoc,show c * (t:K)^(k+1) = S.χ^(k+1) from
    div_mul_cancel₀ _ (pow_ne_zero _ ht),show (t:K) = M.t from rfl,hx,hj,hq]
  rfl

end Turns.ReversalMoment
