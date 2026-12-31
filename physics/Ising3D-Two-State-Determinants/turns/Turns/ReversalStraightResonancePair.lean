import Turns.ReversalStraightResonanceMask

/-!
# The three unordered pairs of negative rays

The orientation of each pair is chosen to use the same cyclic
permutation of the tensor as in the single-axis computation.
-/
noncomputable section
namespace Turns.Reversal.Straight.Mark.Frozen
open Finset Tensor.Resonance
open scoped Polynomial

variable {K : Type*} [Field K]

theorem cut_core {R : Type*} [CommRing R] (D e V B q τ x a b c u v w : Rep R) :
    cut (core D e V B q τ x a b c u v w) =
      core (cut D) (cut e) (cut V) (cut B) (cut q) (cut τ) (cut x)
        (cut a) (cut b) (cut c) (cut u) (cut v) (cut w) := by
  simp only [core,Tensor.tri,map_ofNat,map_one,map_mul,map_add,map_sub]

theorem cut_unmarked (i : Fin 3) (p : Option K) : cut (unmarked i p) = unmarked i p := by
  cases p <;> simp [unmarked,cut_axis]

theorem cut_firstLast (N : ℕ) (i j k : Fin 3) (p : Option K) :
    cut (divided N (firstDet i j k none p)) = divided N (secondDet i j k p) := by
  rw [divided,cut_log,divided,firstDet,cut_core]
  cases p <;> simp [secondDet,cut_param,cut_tau,cut_axis,cut_const,shift,C_zero,unmarked]

theorem cut_firstMiddle (N : ℕ) (i j k : Fin 3) (p : Option K) :
    cut (divided N (firstDet i j k p none)) = divided N (secondDet k i j p) := by
  rw [divided,cut_log,divided,firstDet,cut_core,rotate]
  cases p <;> simp [secondDet,cut_param,cut_tau,cut_axis,cut_const,shift,C_zero,unmarked]

theorem pair_coeff_01 (N : ℕ) {t : Deg} (h : marked t.2.2 = {0,1}) (hb : omitShifts t) :
    (fullRow K N).coeff t = (pairFixed K N 0 1 2).coeff t := by
  have ht : t.2.2 0 < 0 := (mem_filter.mp (show 0 ∈ marked t.2.2 by simp [h])).2
  rw [partial_mask N t 0 ht,← cut_coeff _ hb]
  simp [differences,pairFixed,(frozen_pass (K:=K) N none none).1,cut_firstLast]

theorem pair_coeff_20 (N : ℕ) {t : Deg} (h : marked t.2.2 = {2,0}) (hb : omitShifts t) :
    (fullRow K N).coeff t = (pairFixed K N 2 0 1).coeff t := by
  have ht : t.2.2 0 < 0 := (mem_filter.mp (show 0 ∈ marked t.2.2 by simp [h])).2
  rw [partial_mask N t 0 ht,← cut_coeff _ hb]
  simp [differences,pairFixed,(frozen_pass (K:=K) N none none).2.2,cut_firstLast]

theorem pair_coeff_21 (N : ℕ) {t : Deg} (h : marked t.2.2 = {2,1}) (hb : omitShifts t) :
    (fullRow K N).coeff t = (pairFixed K N 2 1 0).coeff t := by
  have ht : t.2.2 1 < 0 := (mem_filter.mp (show 1 ∈ marked t.2.2 by simp [h])).2
  rw [partial_mask N t 1 ht,← cut_coeff _ hb]
  have h1 (p : Option K) := (frozen_pass N p none).2.1
  simp [differences,delta,h1,map_ofNat,cut_firstMiddle,pairFixed]

end Turns.Reversal.Straight.Mark.Frozen
