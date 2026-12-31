import Turns.ReversalPolesOldSum
import Turns.ReversalPolesOldFilter
import Turns.ReversalPolesOldLane

/-!
# Bounding the parameters before summation

The single-monomial observation is itself a substituted coefficient.
Its nonzero support therefore lies inside the same finite rectangle as
the complete row. This rules out introducing extra terms when the order
of summation over the radial window and the jet support is changed.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Infinity Infinity.Jet Finset
open scoped LaurentPolynomial
variable {K : Type*} [NormedField K] [CharZero K]

theorem lane_bound {m N : ℕ} (hm : m ∈ range 4) {u : Index}
    (hu : u ∈ (logarithm K m N).coeff.support) (n : ℕ) (b : Exp) (a : Extra)
    (ha : lane K m u a b n (core K (logarithm K m N) u) ≠ 0) :
    index u a ∈ Substitute.bound n b := by
  let d := index u a
  let f := logarithm K m N
  let p := projTerm (depth K d N) m d f u a
  let v := PowerSeries.coeff (n + depth K d N) (Decay.expand (regular p))
  have hk : needed d f ≤ depth K d N :=
    le_sup (f:=fun i => needed d (logarithm K i N)) hm
  have ht := lane_of_row m n b d u a f
  rw [ite_eq_left (show index u a = d from rfl), ← Transform.lift_normalized
      (scal K) (x K) m d a (Good.logarithm m N) hk hu] at ht
  have hn : Substitute.coeffAt (Substitute.term (fun _ => v) n d) b ≠ 0 := by
    rw [substitute_term]
    change Substitute.coeffAt (MvPolynomial.X 5 ^ (main d - n) * MvPolynomial.C v * block K d) b ≠ 0
    rw [← old_filter b n (depth K d N) (main d) (block K d) p (proj_cut hm d u hu a)]
    intro hz
    apply ha
    rw [← ht, mul_left_comm, ← glance_apply, ← nsmul_eq_mul, map_nsmul]
    rw [← glance_apply] at hz
    rw [hz,smul_zero]
  exact Substitute.term_support hn

/-- Reading each cleared numerator and summing is identical to reading
the finite sum of the normalized rows. -/
theorem old_observe (n N : ℕ) (b d : Exp) :
    Substitute.coeffAt (Substitute.term
      (fun r => PowerSeries.coeff (n + depth K r N)
        (Decay.expand (regular (numerator K r N)))) n d) b =
      ∑ m ∈ range 4, ∑ u ∈ (logarithm K m N).coeff.support, ∑ a ∈ window d,
        if index u a = d then lane K m u a b n (core K (logarithm K m N) u) else 0 := by
  have hd : Cut (↑(main d + depth K d N : ℕ)) (numerator K d N) := by
    rw [Nat.cast_add]
    exact Cut.numerator d N
  rw [substitute_term, ← old_filter b n _ _ _ _ hd, Transform.lift_sum,
    ← glance_apply,glance_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  exact lane_of_row m n b d u a _

end Turns.Reversal.Straight.Flux
