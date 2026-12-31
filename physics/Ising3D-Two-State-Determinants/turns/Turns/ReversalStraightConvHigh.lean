import Turns.ReversalStraightConvBase
import Turns.ReversalStraightConvBound

/-!
# Highest Laurent coefficient and the reflected polynomial

Reflection reverses the sign of every odd leading term. These signs
multiply under convolution because the geometric weight is additive.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K]

theorem main_add (d e : Exp) : main (d+e) = main d + main e := by
  simp only [main,Pi.add_apply]
  omega

private lemma reflect_top (p : Polynomial K) (n : ℕ) (h : p.natDegree ≤ n) :
    (p.comp (1-Polynomial.X)).coeff n = p.coeff n * (-1)^n := by
  have hq : (1-Polynomial.X : Polynomial K).natDegree = 1 := by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp), Polynomial.natDegree_X]
  rcases h.eq_or_lt with h|h
  · subst n
    have e := Polynomial.coeff_comp_degree_mul_degree (p:=p)
      (q:=1-Polynomial.X) (by simp [hq])
    rw [hq,mul_one,← Polynomial.coeff_natDegree (p:=1-Polynomial.X),hq] at e
    rw [Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_one] at e
    simpa [Polynomial.coeff_natDegree] using e
  · have hc : (p.comp (1-Polynomial.X)).natDegree < n := by
      rwa [Polynomial.natDegree_comp,hq,mul_one]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,
      Polynomial.coeff_eq_zero_of_natDegree_lt hc,zero_mul]

theorem high_eq_signed {f : Exp → K[T;T⁻¹]} (hf : Growth f) (d : Exp) :
    high f (main d) d = (f d).coeff (main d : ℤ) * (-1)^main d := by
  rw [high,regular,Decay.expand_toLaurent,Polynomial.coeff_coe,reflect_top _ _ (hf d)]
  rfl

theorem signed_pair {Z F : Exp → K[T;T⁻¹]} (hz : Growth Z) (hf : Growth F)
    {d : Exp} {ab : Exp × Exp} (h : ab ∈ expPairs d) :
    (Z ab.1 * F ab.2).coeff (main d : ℤ) * (-1)^main d =
      high Z (main ab.1) ab.1 * high F (main ab.2) ab.2 := by
  rw [mem_expPairs.mp h, main_add, Nat.cast_add, coeff_top_mul (hz _) (hf _),
    high_eq_signed hz, high_eq_signed hf, pow_add]
  ring

end Turns.Reversal.Straight.Infinity
