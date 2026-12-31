import Magnetization.SpinCovariance
import Magnetization.SpinLaws

/-!
# Long connections in the covariance sum

Restricting to the marked sites outside the cube allows us to use the
two-point identity for distinct sites. Components of zero mass may be
discarded before choosing a test path for each remaining component.
-/

namespace Magnetization.SpinGraph

open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Endpoint and component pairs that contribute to the long part. -/
noncomputable def longPairs (E : Finset (V × V)) (K h : ℝ) (O : Finset V) (i : V) :
    Finset (V × Finset V) :=
  (O ×ˢ (univ : Finset V).powerset).filter fun p =>
    p.1 ∈ p.2 ∧ mass E K h univ p.2 i p.1 ≠ 0

theorem long_cov (E : Finset (V × V)) (K h : ℝ) (O : Finset V) (i : V) (hi : i ∉ O) :
    (∑ j ∈ O, cov E K h univ i j) =
      ∑ p ∈ longPairs E K h O i, mass E K h univ p.2 i p.1 * miss E K h univ p.2 := by
  rw [longPairs, sum_filter, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [cov_eq_miss E K h univ i j (mem_univ _) (mem_univ _) (ne_of_mem_of_not_mem hj hi).symm]
  refine sum_congr rfl fun T _ => ?_
  by_cases hm : mass E K h univ T i j = 0 <;> simp [hm]

theorem long_mass (E : Finset (V × V)) {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h)
    (O : Finset V) (i : V) :
    h * (∑ p ∈ longPairs E K h O i, mass E K h univ p.2 i p.1) ≤ mean E K h univ i := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hh) (mass_sum E hK hh univ i (mem_univ _))
  rw [longPairs, sum_filter, sum_product, sum_comm]
  refine sum_le_sum fun T _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hj => (mem_filter.mp hj).2.1) (fun j _ _ => mass_nn E hK h univ T i j)

end Magnetization.SpinGraph
