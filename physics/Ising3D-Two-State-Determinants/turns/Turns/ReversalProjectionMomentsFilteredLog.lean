import Turns.ReversalProjectionMomentsFiltration
import Turns.ReversalDecayRing

/-! # Filtered logarithm of the actual graded formula -/
noncomputable section
namespace Turns.Reversal.ProjectionMoments.Pole.Filtration
open PowerSeries Input.Formula

variable {R : Type*} [CommRing R] (u : Filtration R)

theorem c_mem {S : Subring R} {a : R} (ha : a ∈ S) : C a ∈ psRing S := by
  intro n
  rw [coeff_C]
  split
  · exact ha
  · exact S.zero_mem

theorem x_mem (S : Subring R) : X ∈ psRing S := by
  intro n
  rw [coeff_X]
  split <;> simp

theorem phi_mem {P : Phases R⟦X⟧} (h : P ∈ u.ps.phases) :
    φ R P ∈ psRing (psRing u.phases) := by
  apply c_mem
  intro j e
  rw [coeff_lift]
  exact u.coeff_mem (h e) _

variable (A : Input R⟦X⟧)

theorem graded_mem (hp : A.p ∈ u.ps.F 1) (he : A.E ∈ u.ps.F 1) (hq : A.q ∈ u.ps.F 1) :
    graded A ∈ psRing (psRing u.phases) := by
  let S := psRing (psRing u.phases)
  have hy : X ∈ S := x_mem _
  have ht : C X ∈ S := c_mem (x_mem _)
  have hL (i : Fin 3) : L A (φ R) X i ∈ S :=
    S.add_mem S.one_mem (S.mul_mem hy (u.phi_mem
      (u.ps.bounded (bounded_sub (cc _) ((cc _).mul (A.w_bound i))))))
  have hH (i : Fin 3) : H A (φ R) X (C X) i ∈ S :=
    S.add_mem (hL _) (S.mul_mem hy (S.mul_mem (u.phi_mem (u.ps.phases.sub_mem
      (u.ps.scaled ((u.ps.F 1).add_mem hp (Ideal.mul_mem_left _ _ he)) (A.S_bound i))
      (u.ps.bounded (cc _)))) ht))
  have hF (i : Fin 3) : Input.Formula.F A (φ R) X (C X) i ∈ S :=
    S.add_mem (S.add_mem (hL _) (S.mul_mem hy (u.phi_mem
      (u.ps.bounded (((cc _).mul (A.w_bound i)).add (cc _))))))
      (S.mul_mem hy (S.mul_mem (u.phi_mem (u.ps.phases.sub_mem
        (u.ps.scaled ((u.ps.F 1).add_mem ((u.ps.F 1).add_mem hp hq)
          (Ideal.mul_mem_left _ _ he)) (A.S_bound i))
        (u.ps.bounded (cc _)))) ht))
  have hT (i j : Fin 3) : pairTerm A (φ R) X (C X) i j ∈ S :=
    S.mul_mem (S.pow_mem hy _) (S.mul_mem (u.phi_mem
      (u.ps.scaled (Ideal.mul_mem_right _ _ he) (A.pair_bound i j))) ht)
  have hδ (i j k : Fin 3) : delta A (φ R) X (C X) i j k ∈ S :=
    S.sub_mem (S.mul_mem (S.mul_mem (S.sub_mem (hH i) (hF i)) (hF j)) (hF k))
      (S.mul_mem (hT i j) (hF k))
  exact S.add_mem (S.add_mem (S.add_mem (S.mul_mem (S.mul_mem (hF 0) (hF 1)) (hF 2))
    (hδ 0 1 2)) (hδ 1 2 0)) (hδ 2 0 1)

theorem log_mem [Algebra ℚ R] (hp : A.p ∈ u.ps.F 1) (he : A.E ∈ u.ps.F 1)
    (hq : A.q ∈ u.ps.F 1) : logOf (graded A) ∈ psRing (psRing u.phases) := by
  let S := psRing u.phases
  have hs : 1-graded A ∈ psRing S := (psRing S).sub_mem (psRing S).one_mem (u.graded_mem A hp he hq)
  have hr (q : ℚ) : algebraMap ℚ (First R) q ∈ S := by
    rw [PowerSeries.algebraMap_apply]
    exact c_mem (u.bounded (cc _))
  intro y
  have h := Axis.coeff_log_complement (1-graded A) (by simp [graded_constant]) y
  rw [sub_sub_cancel] at h
  rw [h]
  exact S.sum_mem fun k _ => S.mul_mem (hr _) ((psRing S).pow_mem hs k y)

theorem active_mem {P : Phases R} (h : P ∈ u.phases) (w z : ℤ → R)
    (hz : ∀ e, 0 ≤ e → z e = 0) (m : ℕ) (hm : m ≤ 3) :
    active w z P m ∈ u.F m := by
  unfold active project Finsupp.sum
  refine (u.F m).sum_mem fun e _ => ?_
  by_cases he : m ≤ cost e
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (u.mono he (h e))))
  unfold cost at he
  by_cases h₁ : 0 ≤ e.1
  · simp [show 1 ≤ m by omega, hz _ h₁]
  by_cases h₂ : 0 ≤ e.2.1
  · simp [show 2 ≤ m by omega, hz _ h₂]
  simp [show 3 ≤ m by omega, hz _ (show 0 ≤ e.2.2 by omega)]

end Turns.Reversal.ProjectionMoments.Pole.Filtration
