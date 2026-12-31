import Turns.ReversalPolesMarkDegreeBase
import Turns.ReversalStraightMarkRead

/-! # Parameter-degree filtration after active contraction

The r-th active moment adds exactly 2r powers of the sixth
parameter. This bound makes the contraction locally finite even
without using any cancellation in the subsequent spatial moments.
-/

noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Origin
open Finset
open scoped LaurentPolynomial

variable {K : Type*} [CommRing K] {k r N : ℕ}
variable {f g : Rep (Coeff K)}

def contraction (K : Type*) [CommRing K] (k r : ℕ) : Rep (Coeff K) →+ Rep K[T;T⁻¹] where
  toFun := lift K k r
  map_zero' := by
    rw [lift]
    have h : Mark.project (contract K k r) (map_zero _) (0 : Rep (Coeff K)) = 0 := by
      ext d
      rw [project_coeff]
      simp
    rw [h,mul_zero]
  map_add' f g := by
    have h : Mark.project (contract K k r) (map_zero _) (f+g) =
        Mark.project (contract K k r) (map_zero _) f +
        Mark.project (contract K k r) (map_zero _) g := by
      ext d
      simp only [project_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]
    rw [lift,h,mul_add]
    rfl

theorem shift_degree (r : ℕ) : deg (bump r) = 2*r := by
  unfold deg bump
  rw [sum_eq_single 5]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem active_high (k : ℕ) (f : Rep (Coeff K)) (hr : N ≤ r) :
    lift K k r f ∈ high _ N := by
  apply Ideal.mul_mem_right
  apply high_mem.mpr
  intro u hu
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · subst u
    rw [shift_degree] at hu
    omega
  · rfl

theorem lift_high (k r : ℕ) (h : f ∈ high _ N) :
    lift K k r f ∈ high _ N := by
  apply Ideal.mul_mem_left
  apply high_mem.mpr
  intro u hu
  rw [project_coeff,high_mem.mp h u hu,map_zero]

theorem observe_zero {F : Rep K[T;T⁻¹]} {d : Exp}
    (h : F ∈ high _ N) (hd : (∑ i, d i) < N) (j : ℕ) : observe d j F = 0 := by
  rw [observe]
  change (∑ u ∈ F.coeff.support, if u.1 = d then read j (ray K u) (F.coeff u) else 0) = 0
  refine sum_eq_zero fun u hu => ite_eq_right ?_
  intro he
  exact Finsupp.mem_support_iff.mp hu (high_mem.mp h u (by rw [deg,he]; exact hd))

end Turns.Reversal.Straight.Mark.Projection.Origin
