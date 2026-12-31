import Turns.ReversalStraightSubstituteRows

/-! # One-pole test for the second chart

The expansion on the new scale is uniquely determined by the expansion
on the previous scale. It suffices to clear the Taylor row at each fixed
new monomial by some power of 1-X, without uniform control of that power.
The principal coefficients are then obtained directly from the row.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity

open LaurentPolynomial PowerSeries Decay
open scoped LaurentPolynomial PowerSeries

variable {K : Type*} [NormedField K]
  {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ}

def nextRow (a : Input x P c y) (b : Exp) : K⟦X⟧ :=
  PowerSeries.mk (fun n => nextCoeff a n b)

def OnePole (a : Input x P c y) : Prop :=
  ∀ b, ∃ m : ℕ, FiniteTail ((1-X)^m * nextRow a b)

theorem OnePole.realize {a : Input x P c y} (h : OnePole a) (b : Exp) :
    ∃ f : K[T;T⁻¹], Decay.expand f = nextRow a b := by
  obtain ⟨m,hm⟩ := h b
  obtain ⟨A,hA⟩ := hm.polynomial
  refine ⟨LaurentPolynomial.T (-(m:ℤ)) * (A.comp (1-Polynomial.X)).toLaurent,?_⟩
  have hu : IsUnit (1-X : K⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  have hT : Decay.expand (LaurentPolynomial.T (m:ℤ)) = (1-X : K⟦X⟧)^m := by
    have ht : Decay.expand (LaurentPolynomial.T 1) = (1-X : K⟦X⟧) := by
      rw [← Polynomial.toLaurent_X,Decay.expand_toLaurent,Polynomial.X_comp]
      simp
    rw [← ht,←map_pow,T_pow,mul_one]
  apply (hu.pow m).mul_left_cancel
  rw [←hT,←map_mul,←mul_assoc,←T_add,add_neg_cancel,LaurentPolynomial.T_zero,one_mul,
    expand_toLaurent,reflect_twice,hT,hA]

def OnePole.laurent {a : Input x P c y} (h : OnePole a) (b : Exp) : K[T;T⁻¹] :=
  (h.realize b).choose

theorem OnePole.expand_laurent {a : Input x P c y} (h : OnePole a) (b : Exp) :
    Decay.expand (h.laurent b) = nextRow a b := (h.realize b).choose_spec

/-- Integrate only the polar coefficients of the Euler derivative.
The value at index zero is a convention and carries no information. -/
def principal (f : K[T;T⁻¹]) (k : ℕ) :=
  -(∑ j ∈ Finset.range k, f.coeff (-(↑(j+1 : ℕ) : ℤ))) / (k:K)

theorem principal_mul [CharZero K] (f : K[T;T⁻¹]) (k : ℕ) :
    (k:K) * principal f k = -(∑ j ∈ Finset.range k, f.coeff (-(↑(j+1 : ℕ) : ℤ))) := by
  by_cases hk : k = 0
  · simp [hk]
  have hz : (k:K) ≠ 0 := by exact_mod_cast hk
  rw [principal,mul_div_cancel₀ _ hz]

def OnePole.series {a : Input x P c y} (h : OnePole a) (b : Exp) :=
  principal (h.laurent b)

def OnePole.formal [CharZero K] {a : Input x P c y} (h : OnePole a) :
    LaurentRows a h.series where
  F := h.laurent
  rows b n := by rw [h.expand_laurent,nextRow,coeff_mk]
  derivative b k := by
    rw [pole,pole,OnePole.series,principal_mul,principal_mul,Finset.sum_range_succ]
    ring

theorem LaurentRows.unique [CharZero K] {a : Input x P c y} {Q : Exp → ℕ → K}
    (l : LaurentRows a Q) (h : OnePole a) (b : Exp) (k : ℕ) :
    pole Q b k = pole h.series b k := by
  have hf : l.F b = h.laurent b := by
    apply Decay.expand_injective
    ext n
    rw [h.expand_laurent,nextRow,coeff_mk,l.rows]
  induction k with
  | zero => simp [pole]
  | succ k ih =>
    have he := l.derivative b k
    rw [hf] at he
    have ht := h.formal.derivative b k
    change (h.laurent b).coeff _ = _ at ht
    linear_combination he - ht + ih

end Turns.Reversal.Straight.Infinity
