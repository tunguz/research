import Turns.ReversalStraightMarkRows
import Turns.ReversalStraightSubstituteTopFace

/-! # Exact projection on the face ρ = 0

At x=1 the shift used to remove Laurent denominators is invisible.
Every positive moment index has a strictly positive power of ρ, even
after all other factors are multiplied into the logarithm.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark
open scoped LaurentPolynomial Polynomial
open Finset

variable {R : Type*} [CommRing R]

def evalOne (R : Type*) [CommRing R] := LaurentPolynomial.eval₂ (RingHom.id R) 1

theorem clear_eval_one (f : Rep R[T;T⁻¹]) (t : Deg) :
    ((clear f).coeff t).eval 1 = evalOne R (f.coeff t) := by
  have h := congrArg (evalOne R) (clear_coeff f t)
  rw [evalOne, LaurentPolynomial.eval₂_toLaurent,map_mul,
    LaurentPolynomial.eval₂_T,one_zpow,Units.val_one,mul_one] at h
  exact h

namespace Projection

variable {d : Deg} {k r : ℕ}

theorem lift_zero (h : d.1 5 = 0) (hr : r ≠ 0) (F : Rep (Coeff R)) :
    (lift R k r F).coeff d = 0 := by
  by_contra hn
  obtain ⟨i,j,hi,_,he⟩ := mul_split hn
  rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at hi
  split at hi
  · rename_i hi'
    subst i
    rw [←he] at h
    simp [bump] at h
    omega
  · contradiction

theorem lift_first (k : ℕ) (F : Rep (Coeff R)) (d : Deg) :
    (lift R k 0 F).coeff d = contract R k 0 (F.coeff d) := by
  have h : bump 0 = 0 := by simp [bump]
  rw [lift,h,show (AddMonoidAlgebra.single 0 1 : Rep R[T;T⁻¹]) = 1 from rfl,
    one_mul,project_coeff]

variable {K : Type*} [Field K]

theorem row_zero_ρ (n t : ℕ) (hn : 0 < n) (h : d.1 5 = 0) :
    (row K n t).coeff d = ∑ k ∈ range 4, contract K k 0 ((raw K k n t).coeff d) := by
  rw [row,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [AddMonoidAlgebra.coeff_sum,Finset.sum_apply',
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn),lift_first]
  exact fun r _ hr => lift_zero h hr _

theorem row_zero_clear (n t : ℕ) (hn : 0 < n) (h : d.1 5 = 0) :
    ((clear (row K n t)).coeff d).eval 1 =
      ∑ k ∈ range 4, evalOne K (contract K k 0 ((raw K k n t).coeff d)) := by
  rw [clear_eval_one,row_zero_ρ _ _ hn h,map_sum]

end Projection
end Turns.Reversal.Straight.Mark
