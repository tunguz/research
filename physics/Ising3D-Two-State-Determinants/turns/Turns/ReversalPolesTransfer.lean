import Turns.ReversalPolesHigh
import Turns.ReversalStraightGrowthStable
import Turns.ReversalStraightSubstituteCutoff

/-!
# Stabilization of two independently truncated logarithms

At fixed new coefficient, the old series needs only finitely many
parameter monomials. Its logarithm can therefore be truncated at one
common order. That order may depend on the x-degree. A separate
stability statement on the marked side removes this dependence.
-/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset Filter
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K] [CharZero K]

def readWindow (K : Type*) [NormedField K] [CharZero K] (n N : ℕ) (b : Exp) :=
  Substitute.rowCoeff (fun d => PowerSeries.coeff (n + depth K d N)
    (Decay.expand (regular (numerator K d N)))) n b

omit [CharZero K] in
theorem row_scale {f g : Exp → K} {n : ℕ} {b : Exp} (c : K)
    (h : ∀ d ∈ Substitute.bound n b, f d = c * g d) :
    Substitute.rowCoeff f n b = c * Substitute.rowCoeff g n b := by
  rw [Substitute.rowCoeff,Substitute.rowCoeff,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he : Substitute.term f n d = MvPolynomial.C c * Substitute.term g n d := by
    rw [Substitute.term,Substitute.term,h d hd,map_mul]
    ring
  rw [he,Substitute.coeffAt,Substitute.coeffAt,MvPolynomial.coeff_C_mul]

variable {P : Exp → ℕ → K} {x : Point K} {c : ℚ} {y : K}
  {a : Input x P c y}

theorem Stable.substitute (h : Stable a.F) (n : ℕ) (b : Exp) :
    ∀ᶠ N : ℕ in atTop, nextCoeff a n b = (n:K) / 3 * readWindow K n N b := by
  filter_upwards [h.windows (Substitute.bound n b)] with N hN
  apply row_scale
  intro d hd
  exact Represents.twice (f:=a.F) (hN d hd) n

theorem Stable.transfer (h : Stable a.F)
    (hs : ∀ b : Exp, ∃ N : ℕ, ∀ n ≥ N, ∀ t ≥ 3*n, ∀ j : ℕ,
      moment (Mark.Projection.row K n t) b j = moment (Mark.Projection.row K N (3*N)) b j)
    (hw : ∀ b n, ∀ᶠ N : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      readWindow K n N b = 3 * moment (Mark.Projection.row K N t) b n) :
    Infinity.Stable a := by
  intro b
  obtain ⟨N,hN⟩ := hs b
  filter_upwards [eventually_ge_atTop N] with M hM
  filter_upwards [eventually_ge_atTop (3*M)] with t ht
  intro n
  obtain ⟨m, hm, h₁, h₂⟩ :=
    ((eventually_ge_atTop N).and ((h.substitute (a:=a) n b).and (hw b n))).exists
  obtain ⟨u,hu,hw'⟩ := ((eventually_ge_atTop (3*m)).and h₂).exists
  rw [h₁,hw',hN m hm u hu,hN M hM t ht]
  ring

end Turns.Reversal.Straight.Infinity.Jet

