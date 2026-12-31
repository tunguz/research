import Turns.ReversalPolesActiveRing
import Turns.ReversalPolesRead
import Turns.ReversalProjectionFluxDen
import Turns.ReversalProjectionFluxOldScale

/-!
# Vanishing of the active denominator logarithm

In the active chart the factor removed from the determinant uses only
nonnegative phase powers. The scale has phase degree zero, as follows
from its exact inverse equation. The logarithm therefore never supplies
the negative phase power required by the first active channel.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries ProjectionMoments Infinity.Jet

variable (K : Type*) [Field K]

def positivePhase : Subring (Phase K) where
  carrier := {p | ProjectionMoments.Bounded p 0}
  one_mem' := bounded_one
  zero_mem' := bounded_zero
  add_mem' := fun hf hg => Bounded.add hf hg
  neg_mem' := fun hf => Bounded.neg hf
  mul_mem' := fun hf hg => Bounded.mul hf hg

theorem scale_positive : Transform.scale (x K) ∈ gradedSubring (positivePhase K) := by
  have h := Old.scale_inv K
  rw [sub_mul, one_mul, mul_assoc, sub_eq_iff_eq_add] at h
  intro j
  induction j with
  | zero =>
    intro i
    rw [h, map_add, coeff_zero_X_mul, add_zero]
    exact mem_gradedSubring.mp (gradedSubring (positivePhase K)).one_mem 0 i
  | succ j ih =>
    intro i
    rw [h, map_add, coeff_succ_X_mul, coeff_C_mul, x_inv_val, HahnSeries.coeff_add,
      HahnSeries.coeff_single_mul, one_mul]
    exact (positivePhase K).add_mem
      (mem_gradedSubring.mp (gradedSubring (positivePhase K)).one_mem _ i) (ih _)

theorem oldDen_positive (m N : ℕ) (j : Fin 3) (h : j.val < m) :
    oldDen K m N j ∈ gradedSubring (positivePhase K) := by
  let S := gradedSubring (positivePhase K)
  have hu : C (U K j) ∈ S := graded_single (S := positivePhase K) (vc j) 1
  have hx : C ((x K)⁻¹).val ∈ S := graded_single (positivePhase K).one_mem (-2)
  have hy : X ∈ S := graded_X
  have hs : Transform.scale (x K) ∈ S := scale_positive K
  rw [oldDen_active _ _ _ _ h,geom]
  refine S.mul_mem ?_ (S.mul_mem hs (S.sum_mem fun i _ => S.pow_mem (S.mul_mem hs hu) i))
  exact S.sub_mem (S.add_mem (S.neg_mem (S.mul_mem hy hx))
    (S.sub_mem (S.add_mem S.one_mem (S.mul_mem (S.pow_mem hy 2) hx)) hu)) hy

theorem ct_positive {m : ℕ} (hm : 1 ≤ m) (b : Exp) (n : ℕ) {f : Graded (Phase K)}
    (hf : f ∈ gradedSubring (positivePhase K)) : ct m b n f = 0 := by
  rw [ct_apply,read]
  refine Finset.sum_eq_zero fun r _ => ?_
  split
  · apply finsum_eq_zero_of_forall_eq_zero
    intro e
    by_contra he
    have hneg := (slice_sign he).1
    rw [ite_eq_left hm] at hneg
    have hz : ((coeff (b 5-2*r) f).coeff (pick n b r e)).coeff e ≠ 0 := by
      intro hz
      exact he (by simp [slice,peek,hz])
    have hb : ProjectionMoments.Bounded ((coeff (b 5-2*r) f).coeff (pick n b r e)) 0 :=
      mem_gradedSubring.mp hf _ _
    have hc := hb e (Finsupp.mem_support_iff.mpr hz)
    unfold cost at hc
    omega
  · rfl

variable [CharZero K]

theorem logN_positive (N : ℕ) {f : Graded (Phase K)}
    (hf : f ∈ gradedSubring (positivePhase K)) :
    logN N f ∈ gradedSubring (positivePhase K) := by
  have ha (a : ℚ) : algebraMap ℚ (Phase K) a ∈ positivePhase K := by
    have h : algebraMap ℚ (Phase K) =
        AddMonoidAlgebra.singleZeroRingHom.comp (algebraMap ℚ (MvPolynomial (Fin 5) K)) :=
      Subsingleton.elim _ _
    rw [h,RingHom.comp_apply]
    exact ProjectionMoments.cc (algebraMap ℚ (MvPolynomial (Fin 5) K) a)
  let S := gradedSubring (positivePhase K)
  exact S.sum_mem fun _ _ =>
    S.mul_mem (graded_scalar ha _) (S.pow_mem (S.sub_mem S.one_mem hf) _)

theorem ct_oldDen_active (m N : ℕ) (j : Fin 3) (h : j.val < m) (b : Exp) (n : ℕ) :
    ct m b n (logN N (oldDen K m N j)) = 0 :=
  ct_positive K (by omega) b n (logN_positive K N (oldDen_positive K m N j h))

end Turns.Reversal.Straight.Flux
