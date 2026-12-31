import Turns.ReversalStraightSubstituteMark
import Turns.ReversalStraightSubstituteClear
import Turns.ReversalStraightMarkBare
import Turns.ReversalDecayLaurent

/-! # From coefficient identities with Laurent x to LogRows

One formal coefficient equality per derivative row is sufficient. There is
no matching requirement for any negative x-power. The logarithm and all
its pole coefficients are reconstructed from the nonnegative tail.
-/
noncomputable section
namespace Turns.Reversal.Straight
open scoped LaurentPolynomial Polynomial PowerSeries

namespace Mark
variable {R S : Type*} [CommRing R] [CommRing S]

theorem BareBound.project {f : Rep R} {c : ℤ} {m : Finset (Fin 3)}
    (h : BareBound m c f) (φ : R → S) (hφ : φ 0 = 0) : BareBound m c (Mark.project φ hφ f) :=
  fun d hd => h d (fun hz => hd (by rw [project_coeff,hz,hφ]))

theorem BareBound.clear {f : Rep R[T;T⁻¹]} {c : ℤ} {m : Finset (Fin 3)}
    (h : BareBound m c f) : BareBound m c (Mark.clear f) :=
  h.project _ (clearAt_zero _)

end Mark

namespace Infinity
open Mark PowerSeries Decay.PoleGroup

variable {K : Type*} [NormedField K] {d : Exp} {w : K⟦X⟧}

def LogRow.BareBound (l : LogRow d w) :=
  ∀ m : Finset (Fin 3), m.card = 1 → Mark.BareBound m 0 l.F

def moment (f : Rep K[T;T⁻¹]) (d : Exp) (n : ℕ) :=
  coeff (n+shift f) (phaseRow (clear f) d)

def LogRow.of_moment (f : Rep K[T;T⁻¹]) (hg : ∀ m, Good m 0 f)
    (hc : ∀ n : ℕ, (n:K) * moment f d n = coeff n w) : LogRow d w where
  z := tail (shift f) (phaseRow (clear f) d)
  F := clear f
  M := shift f
  poly := -PowerSeries.trunc (shift f) (phaseRow (clear f) d)
  good m := (hg m).clear
  cleared := by rw [mul_comm,tail_mul,Polynomial.coe_neg,sub_eq_add_neg,add_comm]
  derivative := by
    ext n
    rw [Ising3D.coeff_X_mul_derivative,coeff_tail]
    exact hc n

theorem LogRow.of_moment_bare (f : Rep K[T;T⁻¹]) (hg : ∀ m, Good m 0 f)
    (hc : ∀ n : ℕ, (n:K) * moment f d n = coeff n w)
    (hb : ∀ m : Finset (Fin 3), m.card = 1 → Mark.BareBound m 0 f) :
    (LogRow.of_moment f hg hc).BareBound :=
  fun m hm => (hb m hm).clear

variable {x : Point K} {P : Exp → ℕ → K} {y : K} {c : ℚ}
    {a : Input x P c y}

def LogRows.of_moments (a : Input x P c y) (f : Exp → Rep K[T;T⁻¹])
    (hg : ∀ d m, Good m 0 (f d))
    (hc : ∀ d (n : ℕ), (n:K) * moment (f d) d n = nextCoeff a n d) :
    LogRows a :=
  fun d => LogRow.of_moment (f d) (hg d)
    (fun n => by rw [nextRow,coeff_mk]; exact hc d n)

end Infinity
end Turns.Reversal.Straight
