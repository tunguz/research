import Turns.ReversalStraightTaylorChangeProduct

/-!
# Exponents of the mixed-chart monomials

The inactive pair contributes one power of the inverse Taylor variable
for each copy of either exponent. The first exponent also shifts the
moment window. On a nonzero projection the second exponent is twice
the wave count, which cancels the other shift in the Taylor degree.
-/

noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet.Change
open Finset

def bump (m : ℕ) (q : Pairs) : Extra :=
  fun j => if j.val < m then 0 else q j 0

def wave (m : ℕ) (q : Pairs) : Extra :=
  fun j => if j.val < m then 0 else q j 1

variable (m : ℕ) (u : Index) (q : Pairs)

theorem total_low (i : Fin 16) (hi : i.val < 5) :
    total m u q i = u i := by
  rw [total,Finsupp.add_apply,flatBase_apply,ite_eq_left (by omega),Finset.sum_apply']
  refine add_eq_left.mpr (sum_eq_zero fun j _ => ?_)
  rw [part]
  split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
    split_ifs <;> omega

theorem total_five : total m u q 5 = u 5 + ∑ j, bump m q j := by
  rw [total,Finsupp.add_apply,flatBase_apply,ite_eq_left (by decide),Finset.sum_apply']
  refine congrArg (u 5 + ·) (sum_congr rfl fun j _ => ?_)
  rw [part,bump]
  split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
    split_ifs <;> omega

theorem total_six : total m u q 6 = u 6 + ((∑ j, bump m q j) + ∑ j, wave m q j) := by
  rw [total,Finsupp.add_apply,flatBase_apply,ite_eq_left (by decide),Finset.sum_apply',
    ← sum_add_distrib]
  refine congrArg (u 6 + ·) (sum_congr rfl fun j _ => ?_)
  rw [part,bump,wave]
  split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
    split_ifs <;> omega

theorem total_phase (j : Fin 3) (hj : j.val < m) :
    total m u q (vi j) = u (vi j) ∧ total m u q (zi j) = u (zi j) := by
  have hv (k : Fin 3) : part m u k (q k) (vi j) = if k = j then u (vi j) else 0 := by
    by_cases hk : k = j
    · subst k
      rw [part,ite_eq_left hj,flatActive,Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by simp [Fin.ext_iff, vi, zi]),add_zero,ite_eq_left rfl]
    rw [ite_eq_right hk,part]
    split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
      split_ifs <;> omega
  have hz (k : Fin 3) : part m u k (q k) (zi j) = if k = j then u (zi j) else 0 := by
    by_cases hk : k = j
    · subst k
      rw [part,ite_eq_left hj,flatActive,Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by simp [Fin.ext_iff, vi, zi]),zero_add,ite_eq_left rfl]
    rw [ite_eq_right hk,part]
    split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
      split_ifs <;> omega
  simp only [total,Finsupp.add_apply,flatBase_apply,Finset.sum_apply',hv,hz,sum_ite_eq',
    mem_univ,ite_true]
  simp [vi,zi,show ¬ (10 + j.val < 7) by omega, show ¬ (13 + j.val < 7) by omega]

theorem total_wave (j : Fin 3) (hj : ¬ j.val < m) :
    total m u q (wi j) = q j 1 := by
  have hw (k : Fin 3) : part m u k (q k) (wi j) = if k = j then q j 1 else 0 := by
    rw [part]
    by_cases hk : k = j
    · subst k
      rw [ite_eq_right hj,flatIndex,Finsupp.add_apply,Finsupp.single_eq_same,
        Finsupp.add_apply,Finsupp.single_eq_of_ne (by simp [Fin.ext_iff,wi]; omega),
        Finsupp.single_eq_of_ne (by simp [Fin.ext_iff,wi]; omega),zero_add,zero_add,ite_eq_left rfl]
    rw [ite_eq_right hk]
    split <;> simp only [flatActive,flatIndex,Finsupp.add_apply,Finsupp.single_apply,
      wi,vi,zi,Fin.ext_iff] <;>
      split_ifs <;> omega
  simp only [total,Finsupp.add_apply,flatBase_apply,Finset.sum_apply',hw,sum_ite_eq',
    mem_univ,ite_true]
  simp [wi]

theorem total_index (r : Extra) :
    index (total m u q) r = index u (r + bump m q) := by
  rw [index,index,total_low _ _ _ 0 (by decide),total_low _ _ _ 1 (by decide),
    total_low _ _ _ 2 (by decide),total_low _ _ _ 3 (by decide),
    total_low _ _ _ 4 (by decide),total_five]
  simp only [Pi.add_apply,sum_add_distrib]
  rw [add_assoc, add_comm (∑ j, bump m q j)]

variable (K : Type*) [CommRing K]

theorem total_weight (r : Extra) (j : Fin 3) :
    (phaseWeight m (total m u q) r j : K) =
    readAxis K m u j ((r + bump m q) j) (q j) := by
  rw [phaseWeight,readAxis,Pi.add_apply,bump]
  by_cases hj : j.val < m
  · simp only [ite_eq_left hj, add_zero, (total_phase m u q j hj).1, (total_phase m u q j hj).2]
  · simp only [ite_eq_right hj, total_wave m u q j hj, Nat.add_sub_cancel,
      Nat.le_add_left, true_and]
    split <;> simp

theorem sum_wave (r : Extra) (h : ∏ j, phaseWeight m (total m u q) r j ≠ 0) :
    (∑ j, wave m q j) = 2 * waveCount m r := by
  rw [waveCount,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [wave]
  split
  · simp
  · rename_i hj
    by_contra he
    apply h
    refine prod_eq_zero (mem_univ j) ?_
    rw [phaseWeight,ite_eq_right hj,total_wave m u q j hj,ite_eq_right he]

end Turns.Reversal.Straight.Infinity.Jet.Change
