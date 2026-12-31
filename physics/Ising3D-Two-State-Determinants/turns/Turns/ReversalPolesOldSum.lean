import Turns.ReversalPolesOldCommon

/-!
# High Laurent coefficients as an observation of the normalized finite rows

Each sum interchange uses finite supports specified before substitution.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset
open scoped LaurentPolynomial

variable {K : Type*} [NormedField K]

/-- Read off one coefficient with zero spatial exponent. -/
def glance (n : ℕ) (b : Exp) : Graded (Phase K) →+ K where
  toFun F := peek F (b 5) (pick n b 0 0) 0 b
  map_zero' := by simp [peek]
  map_add' F G := by simp [peek]

theorem glance_apply (n : ℕ) (b : Exp) (F : Graded (Phase K)) :
    glance n b F = peek F (b 5) (pick n b 0 0) 0 b := rfl

theorem substitute_term (a : Exp → K) (n : ℕ) (d : Exp) :
    Substitute.term a n d =
      MvPolynomial.X 5 ^ (main d - n) * MvPolynomial.C (a d) * block K d := by
  unfold Substitute.term block
  ac_rfl

variable [CharZero K]

theorem proj_cut {m N : ℕ} (hm : m ∈ range 4) (d : Exp) (u : Index)
    (hu : u ∈ (logarithm K m N).coeff.support) (a : Extra) :
    Cut (↑(main d + depth K d N : ℕ))
      (projTerm (depth K d N) m d (logarithm K m N) u a) := by
  have hk : needed d (logarithm K m N) ≤ depth K d N :=
    le_sup (f:=fun m => needed d (logarithm K m N)) hm
  rw [projTerm]
  split
  · rename_i hr
    subst d
    apply Cut.scale
    refine (((Good.logarithm m N) u).mul (Cut.yp _)).mono ?_
    have h₀ := le_sup (f:=fun u : Index => u 6) hu
    have h₁ := count m a
    rw [needed] at hk
    change u 5 + (∑ j, a j) + _ ≤ _ at hk
    have hk' : u 5 + (∑ j, a j) + u 6 ≤ depth K (index u a) N :=
      (Nat.add_le_add_left h₀ _).trans hk
    have he : main (index u a) = u 0 + u 1 + u 2 + (u 5 + ∑ j, a j) := rfl
    rw [wd,he]
    omega
  · exact Cut.zero

theorem glance_sum (n N : ℕ) (b d : Exp) :
    glance n b (polymap K (block K d) *
      Transform.rowSum (scal K) (x K) d N) =
    ∑ m ∈ range 4, ∑ u ∈ (logarithm K m N).coeff.support, ∑ a ∈ window d,
      glance n b (polymap K (block K d) *
        ((Mark.Projection.factor m : Graded (Phase K)) *
        Transform.rowTerm (scal K) (x K) m d (logarithm K m N) u a)) := by
  simp only [Transform.rowSum, Transform.row, Mark.Projection.factor, mul_sum, map_sum]

end Turns.Reversal.Straight.Flux
