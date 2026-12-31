import Turns.ReversalPolesMarkZero
import Turns.ReversalPolesMarkLift
import Turns.ReversalStraightMarkWindow

/-!
# Active truncation errors in the constant term

Reduction modulo the positive-degree ideal gives an exact product
of the truncated factors 1 - Vᵢᵗ. The difference from one survives
in that quotient, but it is invisible in the active contraction
after multiplication by anything of negative degree at most t.
-/

noncomputable section
namespace Turns.Reversal.Straight.Mark.Projection.Origin
open Window Finset
variable {K : Type*} [Field K] {k n t : ℕ}

theorem factor_close (K : Type*) [Field K] (k t : ℕ) (i : Fin 3) :
    Close k t 0 (1 : Rep (Coeff K)) (C (factor0 (datum K k t) i)) := by
  by_cases hi : i.val < k
  · have h : factor0 (datum K k t) i = 1 - (ProjectionMoments.V i : Coeff K)^t := by
      simp only [factor0,datum,decide_eq_true_eq,ite_eq_left hi]
      rw [← neg_sub,neg_mul,mul_geom_sum,neg_sub]
    rw [h]
    apply Close.single 0 ProjectionMoments.bounded_one
    · have hv : ProjectionMoments.Bounded ((ProjectionMoments.V i : Coeff K)^t) 0 :=
        by simpa using (ProjectionMoments.vc (R:=LaurentPolynomial K) i).pow t
      rw [sub_eq_add_neg]
      exact ProjectionMoments.bounded_one.add hv.neg
    · rw [sub_sub_cancel]
      exact high_v i hi t le_rfl
  · have h : factor0 (datum K k t) i = 1 := by simp [factor0,datum,hi]
    rw [h,C_one]
    exact Close.one

theorem initial_close (K : Type*) [Field K] (k t : ℕ) :
    Close k t 0 (1 : Rep (Coeff K)) (C (initial (datum K k t))) := by
  have h := factor_close K k t
  rw [initial,C_mul,C_mul]
  simpa only [one_mul] using ((h 0).mul (h 1)).mul (h 2)

def correction {R : Type*} [CommRing R] (d : Data R) := C (initial d) - 1

theorem reduced_mem {R : Type*} [CommRing R] (d : Data R) (hn : 0 < n) :
    d.determinant n - correction d - 1 ∈ high R 1 := by
  rw [correction,sub_sub,sub_add_cancel]
  apply Ideal.Quotient.eq.mp
  exact determinant _ d hn fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (param_mem i)

theorem lift_correct (ht : 3*n ≤ t)
    (hl : Low 3 ((datum K k t).determinant n)) (r : ℕ) :
    lift K k r (raw K k n t) =
      lift K k r (logSum n (logWeight K)
        ((datum K k t).determinant n - correction (datum K k t))) := by
  have hz : Close k t 0 0 (correction (datum K k t)) := by
    simpa only [correction,sub_self] using ((initial_close K k t).sub Close.one)
  have hs := (Close.eq hl).sub (hz.weaken (by decide : 0 ≤ 3))
  rw [sub_zero] at hs
  exact (hs.logSum n).lift_eq ht r

end Turns.Reversal.Straight.Mark.Projection.Origin
