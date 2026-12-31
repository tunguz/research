import Turns.ReversalPolesRead
import Turns.ReversalPolesFluxLog

/-!
# Passive logarithms vanish in the straight phase projection

A passive coordinate must have exponent zero in every observation.
The logarithms of the two opposite rays have strictly positive and
strictly negative exponents there, respectively. The filtration then
justifies replacing their sum by the log of their product.
-/

noncomputable section
namespace Turns.Reversal.Straight.Flux
open PowerSeries Finset ProjectionMoments

variable {K : Type*} [CommRing K]

theorem ct_phase_zero (m : ℕ) (b : Exp) (n : ℕ) {e : Exponents}
    (he : ¬passive m e) (i : ℤ) (c : MvPolynomial (Fin 5) K) :
    ct m b n (tick i (AddMonoidAlgebra.single e c)) = 0 := by
  rw [ct_apply,read]
  refine sum_eq_zero fun r _ => ?_
  split
  · apply finsum_eq_zero_of_forall_eq_zero
    intro a
    rw [slice]
    split
    · rename_i ha
      have hne : e ≠ a := fun h => he (h.symm ▸ ha)
      rw [peek,tick,coeff_C]
      split
      · rw [HahnSeries.coeff_single]
        split
        · rw [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right hne]
          simp
        · simp
      · simp
    · rfl
  · rfl

private theorem tick_pow (i : ℤ) (a : Phase K) (k : ℕ) :
    tick i a ^ k = tick (k • i) (a^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,tick_mul,succ_nsmul,pow_succ]

private theorem passive_nsmul (m : ℕ) (j : Fin 3) (hj : ¬ j.val < m)
    (k : ℕ) {e : Exponents} (he : e = axis j ∨ e = -axis j) :
    ¬passive m ((k+1) • e) := by
  rcases he with rfl | rfl <;> fin_cases j <;>
    simp [axis,passive] at * <;> omega

private theorem rational_tick [Algebra ℚ K] (r : ℚ) :
    algebraMap ℚ (Graded (Phase K)) r =
      tick 0 (AddMonoidAlgebra.single 0 (algebraMap ℚ (MvPolynomial (Fin 5) K) r)) := by
  have h : algebraMap ℚ (Graded (Phase K)) =
      C.comp (HahnSeries.C.comp (AddMonoidAlgebra.singleZeroRingHom.comp
        (algebraMap ℚ (MvPolynomial (Fin 5) K)))) := Subsingleton.elim _ _
  rw [h]
  rfl

private theorem log_ray_zero {A B : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup B]
    (L : Graded A →+ B) (N : ℕ) (a : A)
    (ht : ∀ (r : ℚ) (k : ℕ), L (algebraMap ℚ (Graded A) r * tick 1 a ^ (k+1)) = 0) :
    L (logN N (1-tick 1 a)) = 0 := by
  rw [logN,map_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [sub_sub_cancel,ht]

private theorem tick_single (k : ℕ) (e : Exponents) (c : MvPolynomial (Fin 5) K) :
    tick 0 (AddMonoidAlgebra.single 0 c : Phase K) *
      tick 1 (AddMonoidAlgebra.single e 1 : Phase K) ^ k =
    tick (k • (1:ℤ)) (AddMonoidAlgebra.single (k • e) c) := by
  rw [tick_pow,tick_mul,AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single,zero_add,zero_add,one_pow,mul_one]

theorem passive_ray [Algebra ℚ K] (m : ℕ) (b : Exp) (n N : ℕ)
    (j : Fin 3) (hj : ¬j.val < m)
    {e : Exponents} (he : e = axis j ∨ e = -axis j) :
    ct m b n (logN N
      (1 - tick 1 (AddMonoidAlgebra.single e 1 : Phase K))) = 0 := by
  apply log_ray_zero (A:=Phase K)
  intro r k
  rw [rational_tick (K:=K),tick_single]
  exact ct_phase_zero _ _ _ (passive_nsmul _ _ hj k he) _ _

theorem passive_factor (K : Type*) [CommRing K] (j : Fin 3) :
    1 + C (x K).val - C (Flux.W K j) =
      (1 - tick 1 (V j)) * (1 - tick 1 (ProjectionMoments.W j)) := by
  change 1 + tick 2 1 - tick 1 (V j + ProjectionMoments.W j) = _
  rw [← tick_add,sub_mul,one_mul,mul_sub,mul_one,tick_mul,VW]
  norm_num
  ring

private theorem tick_close (a : Phase K) : Close 1 (1-tick 1 a) 1 := by
  apply Close.symm
  rw [Close,sub_sub_cancel]
  exact At.tick _ _

theorem passive_log (K : Type*) [Field K] [CharZero K]
    (m : ℕ) (b : Exp) (n N : ℕ) (j : Fin 3) (hj : ¬j.val < m)
    (hN : reach b n < (N:ℤ)) :
    ct m b n (logN N (1 + C (x K).val - C (Flux.W K j))) = 0 := by
  rw [passive_factor,ct_close (logN_mul N (tick_close _) (tick_close _)) hN,map_add]
  exact (congrArg₂ (·+·) (passive_ray (K:=K) m b n N j hj (e:=axis j) (.inl rfl))
    (passive_ray (K:=K) m b n N j hj (e:=-axis j) (.inr rfl))).trans (zero_add _)

end Turns.Reversal.Straight.Flux
