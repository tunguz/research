import Turns.ReversalStraightSubstitutePole
import Turns.ReversalStraightMark

/-!
# Projecting a finite marked row on the new straight chart

A representation at one monomial may be multiplied through by an
arbitrarily large power of x. No bound is needed on the discarded
polynomial or on the negative powers of any inactive phase.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity
open scoped LaurentPolynomial Polynomial PowerSeries
open PowerSeries ProjectionMoments Mark

variable {K : Type*} [NormedField K]

/-- The transformation from the logarithm in τ to x ∂ₓ of that logarithm. -/
theorem euler_of_laurent (f : K[T;T⁻¹]) :
    ∃ g : K[T;T⁻¹], Decay.expand g = X * derivative (Decay.expand f) ∧
      ∀ k : ℕ, g.coeff (-(↑(k+1 : ℕ) : ℤ)) =
        (k:K)*f.coeff (-(k:ℤ)) - ((k+1:ℕ):K)*f.coeff (-(↑(k+1:ℕ):ℤ)) := by
  obtain ⟨q,hq,hc⟩ := Decay.exists_euler f
  refine ⟨q-LaurentPolynomial.T (-1)*q,?_,?_⟩
  · have h1 : Decay.expand (LaurentPolynomial.T 1) = (1-X : K⟦X⟧) := by
      rw [←Polynomial.toLaurent_X,Decay.expand_toLaurent,Polynomial.X_comp]
      simp
    have hi : Decay.expand (LaurentPolynomial.T (-1))*(1-X : K⟦X⟧) = 1 := by
      rw [← h1,←map_mul,←LaurentPolynomial.T_add,neg_add_cancel,LaurentPolynomial.T_zero,map_one]
    rw [map_sub,map_mul,hq]
    linear_combination derivative (Decay.expand f) * hi
  · intro k
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      LaurentPolynomial.T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,
      show -(-1)+(-(↑(k+1:ℕ):ℤ)) = -(k:ℤ) by omega,hc,hc]
    push_cast
    ring

def phaseRow (f : Rep K[X]) (d : Exp) : K⟦X⟧ :=
  ∑ t ∈ f.coeff.support, if t.1 = d then
    (↑(f.coeff t) : K⟦X⟧) * (1-X)^t.2.1 * ∏ i, omegaSeries K (t.2.2 i)
    else 0

/-- The logarithm at one fixed parameter monomial, multiplied by a
power of x to remove the Laurent shift. The correction is polynomial. -/
structure LogRow (d : Exp) (w : K⟦X⟧) where
  z : K⟦X⟧
  F : Rep K[X]
  M : ℕ
  poly : K[X]
  good : ∀ m, Good m 0 F
  cleared : X^M * z = (↑poly : K⟦X⟧) + phaseRow F d
  derivative : X * PowerSeries.derivative z = w

namespace LogRow
variable {d : Exp} {w : K⟦X⟧} (l : LogRow d w)

theorem atMost {k : ℕ}
    (hr : ∀ t ∈ l.F.coeff.support, t.1 = d → ∑ i, AtMost.cost (t.2.2 i) ≤ k+t.2.1) :
    AtMost k l.z := by
  apply AtMost.cancel (m:=l.M)
  rw [l.cleared]
  apply (AtMost.poly _).add
  apply AtMost.sum
  intro t ht
  split
  · rename_i he
    exact AtMost.factor _ _ _ (hr t ht he)
  · exact AtMost.zero

theorem realizes : ∃ f : K[T;T⁻¹], Decay.expand f = l.z := by
  apply AtMost.realize (n:=l.F.coeff.support.sup (fun t => ∑ i, AtMost.cost (t.2.2 i)))
  exact l.atMost fun t ht _ => Nat.le_add_right_of_le (Finset.le_sup (f:=fun t : Deg =>
    ∑ i, AtMost.cost (t.2.2 i)) ht)

def asLaurent := l.realizes.choose

theorem expansion : Decay.expand l.asLaurent = l.z := l.realizes.choose_spec

theorem cost_identity (z : Fin 3 → ℤ) :
    (∑ i, AtMost.cost (z i)) + (marked z).card = 2 * negSum z := by
  simp only [negSum,marked,Finset.sum_filter,Finset.card_filter,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold AtMost.cost
  split <;> omega

theorem supported {k : ℕ} (hp : 0 < k)
    (hc : l.asLaurent.coeff (-(k:ℤ)) ≠ 0) : Straight.Supported d k := by
  by_contra hn
  apply hc
  apply AtMost.excludes (n:=k-1) _ (by omega)
  rw [l.expansion]
  apply l.atMost
  rintro ⟨e,a,z⟩ ht he
  change e = d at he
  subst e
  change (∑ i, AtMost.cost (z i)) ≤ k-1+a
  have hc' : l.F.coeff (d,a,z) ≠ 0 := Finsupp.mem_support_iff.mp ht
  by_contra! hv
  apply hn
  apply hits l.good hp hc'
  have := cost_identity z
  omega

end LogRow

variable {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ}
    {a : Input x P c y}

abbrev LogRows (a : Input x P c y) := ∀ d, LogRow d (nextRow a d)

def LogRows.principal (l : LogRows a) (d : Exp) (k : ℕ) :=
  (l d).asLaurent.coeff (-(k:ℤ))

theorem LogRows.supported (l : LogRows a) (d : Exp) (k : ℕ) (hp : 0 < k)
    (hc : l.principal d k ≠ 0) : Straight.Supported d k :=
  (l d).supported hp hc

def LogRows.derive (l : LogRows a) : LaurentRows a l.principal where
  F d := (euler_of_laurent (l d).asLaurent).choose
  rows d n := by
    rw [(euler_of_laurent (l d).asLaurent).choose_spec.1,(l d).expansion,(l d).derivative,
      nextRow,coeff_mk]
  derivative d := (euler_of_laurent (l d).asLaurent).choose_spec.2

end Turns.Reversal.Straight.Infinity
