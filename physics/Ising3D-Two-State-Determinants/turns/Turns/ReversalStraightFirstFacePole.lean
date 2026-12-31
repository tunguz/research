import Turns.ReversalStraightFirstFaceSimple
import Turns.Decay

/-! # Reading the first pole before removing negative powers of Y

F is the Y-series prior to applying the Laurent shift Y⁻ʳ. The polynomial
ambiguity includes the discarded powers at Y = 0. This formulation avoids
Taylor expansion of Y⁻ʳ at zero.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face
open PowerSeries ProjectionMoments
open scoped LaurentPolynomial Polynomial
variable {R : Type*} [CommRing R]

def Proper (r : ℕ) (F : R⟦X⟧) (P : ℕ → R) : Prop :=
  ∃ f : R[T;T⁻¹], Pole.Poly (Decay.expand f * X^r - F) ∧
    ∀ k : ℕ, 0 < k → P k = f.coeff (-(k:ℤ))

theorem expand_T (n : ℕ) :
    Decay.expand (LaurentPolynomial.T n) = (1-X : R⟦X⟧)^n := by
  have h : Decay.expand (LaurentPolynomial.T 1) = (1-X : R⟦X⟧) := by
    rw [Decay.expand,LaurentPolynomial.eval₂_T,zpow_one]
    rfl
  rw [← h,← map_pow,LaurentPolynomial.T_pow,mul_one]

theorem unshift (r : ℕ) {F : R⟦X⟧} (h : Pole.Poly (F*X^r)) : Pole.Poly F := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n, fun i hi => ?_⟩
  simpa using hn (i+r) (by omega)

theorem at_origin (p : R[X]) : p.toLaurent.coeff 0 = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,Polynomial.eval_add]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T,← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Polynomial.eval_monomial]
    cases n <;> simp
    intro h; omega

namespace Proper
variable {r : ℕ} {F : R⟦X⟧} {P : ℕ → R} {k n : ℕ}

theorem above (h : Proper r F P) (hF : Pole.Poly (F*(1-X)^n)) (hk : n < k) :
    P k = 0 := by
  obtain ⟨f,hf,he⟩ := h
  have hp := (hf.mul ((Pole.Poly.one.sub Pole.Poly.X).pow n)).add hF
  have hz : Pole.Poly (Decay.expand (f*LaurentPolynomial.T n)) := by
    apply unshift r
    rw [map_mul,expand_T]
    convert hp using 1
    ring
  obtain ⟨j,hj⟩ := hz
  have ht : Decay.FiniteTail (Decay.expand (f*LaurentPolynomial.T n)) :=
    ⟨j+1,fun a ha => hj _ ha⟩
  have hc := Decay.principal_eq_zero_of_finiteTail ht
    (show (n : ℤ)-k < 0 by omega)
  rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,
    show (n : ℤ)-k + -n = -k by omega] at hc
  rw [he k (by omega),hc]

theorem regular (h : Proper r F P) (hF : Pole.Poly F) (hk : 0 < k) :
    P k = 0 := h.above (by simpa using hF : Pole.Poly (F*(1-X)^0)) hk

theorem leading (h : Proper 0 F P) (hk : 0 < k) (p : R[X])
    (hp : F*(1-X)^k = (p : R⟦X⟧)) : P k = p.eval 1 := by
  obtain ⟨f,hf,he⟩ := h
  rw [pow_zero,mul_one] at hf
  obtain ⟨g,hg⟩ := hf.polynomial
  let q : R[X] := p + g*(1-Polynomial.X)^k
  have hq : f*LaurentPolynomial.T k = (q.comp (1-Polynomial.X)).toLaurent := by
    apply Decay.expand_injective
    rw [map_mul,expand_T,Decay.expand_toLaurent,Decay.reflect_twice]
    unfold q
    rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,
      Polynomial.coe_one,Polynomial.coe_X,← hg,← hp]
    ring
  have hq₀ := congrArg (fun u : R[T;T⁻¹] => u.coeff 0) hq
  rw [LaurentPolynomial.T,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,zero_add,
    at_origin,Polynomial.eval_comp,Polynomial.eval_sub,Polynomial.eval_one,
    Polynomial.eval_X,sub_zero] at hq₀
  rw [he k hk,hq₀]
  simp [q,zero_pow hk.ne']

end Proper
end Turns.Reversal.Straight.First.Face

