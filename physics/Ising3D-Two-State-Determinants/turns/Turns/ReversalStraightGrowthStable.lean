import Turns.ReversalStraightGrowthTaylor

/-! # Choosing one common logarithm window on a finite parameter slice -/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Filter PowerSeries
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K] {f : Exp → K[T;T⁻¹]}

def Stable (f : Exp → K[T;T⁻¹]) : Prop :=
  ∀ d, ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, coeff n (Decay.expand (f d)) =
    (n:K)/6 * coeff (n + depth K d N) (Decay.expand (numerator K d N))

theorem Stable.taylor (h : Stable f) : Taylor f :=
  fun d => (h d).exists

theorem Stable.growth (h : Stable f) : Growth f := h.taylor.growth

theorem Stable.windows (h : Stable f) (s : Finset Exp) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ s, Represents d N (f d) := by
  rw [eventually_all_finset]
  intro d _
  filter_upwards [h d] with N hN
  exact ⟨_,remove_low _ _ _ (fun n => (hN n).trans (coeff_divided d N n).symm)⟩

theorem Stable.slice (h : Stable f) (n : ℕ) :
    ∃ N : ℕ, 2*n ≤ N ∧ ∀ d ∈ top n, Represents d N (f d) :=
  ((eventually_ge_atTop (2*n)).and (h.windows (top n))).exists

end Turns.Reversal.Straight.Infinity.Jet
