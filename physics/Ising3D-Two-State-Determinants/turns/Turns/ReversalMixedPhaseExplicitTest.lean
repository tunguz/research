import Turns.ReversalMixedPhaseExplicitDegree

/-!
# Reading the active term directly through the combined grading

The extra marker η selects a single homogeneous piece of the logarithm.
At moment order zero every inactive phase maps to one. The only active
monomials at that degree have first exponent exactly -1.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase.Explicit
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree
open Turns.Projection.Jet Pole.Explicit

variable {R : Type*} [CommRing R]

theorem convert_single (e : Exponents) (u : A R) (d : ℕ) :
    coeff d (convertPhases R (AddMonoidAlgebra.single e u)) =
      AddMonoidAlgebra.single e (scalar R (coeff d u)) := by
  ext i
  rw [convertPhases,RingHom.comp_apply,Pole.coeff_lift,pm,
    AddMonoidAlgebra.mapRingHom_single,AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

theorem eta_pow (n : ℕ) :
    eta R ^ n = AddMonoidAlgebra.single 0 ((C (C X))^n) := by
  change (AddMonoidAlgebra.singleZeroRingHom (C (C X : R⟦X⟧⟦X⟧)))^n = _
  rw [← map_pow]
  rfl

theorem omega_at_zero (e : ℤ) : constantCoeff (omegaSeries R e) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,omega_coeff]
  simp

theorem test_single (e : Exponents) (u : R⟦X⟧) :
    Pole.test R 1 0 (AddMonoidAlgebra.single e u) =
      if e.1 < 0 then -constantCoeff u else 0 := by
  change coeff 0 (Pole.T _ _ _ _) = _
  rw [Pole.T_single,coeff_zero_eq_constantCoeff_apply]
  by_cases h : e.1 < 0 <;> simp [Pole.channel,xi_eq,h,omega_at_zero]

theorem marked_single (e : Exponents) (u : A R) (n j d : ℕ) (he : cost e ≤ n) :
    coeff 1 (coeff j (Pole.test R⟦X⟧⟦X⟧ 1 0
      (eta R^n * coeff d (convertPhases R (AddMonoidAlgebra.single e u))))) =
      if n = 1 then -coeff j (coeff d
        (Face.one.project (RingHom.id (A R)) 1 (AddMonoidAlgebra.single e u))) else 0 := by
  rw [convert_single,eta_pow,AddMonoidAlgebra.single_mul_single,zero_add,test_single,
    Face.single]
  by_cases h : n=1
  · subst n
    have hp : Face.one.pick 1 e ↔ e.1 < 0 := by
      unfold cost at he
      simp only [Face.pick]
      omega
    by_cases ht : e.1 < 0 <;>
      simp [hp,ht,scalar,coeff_C_mul,coeff_map,coeff_mul_C,coeff_X]
  · rw [ite_eq_right h]
    by_cases ht : e.1 < 0
    · rw [ite_eq_left ht,scalar,RingHom.comp_apply,map_mul,map_pow,constantCoeff_C,
        constantCoeff_C,map_neg,map_neg,← map_pow C,coeff_C_mul,coeff_map,
        coeff_mul_C,coeff_X_pow,ite_eq_right (Ne.symm h),zero_mul,neg_zero]
    · simp [ht]

theorem test_term {n : ℕ} (g : Phases (A R)) (hg : Bounded g n) (j d : ℕ) :
    coeff 1 (coeff j (Pole.test R⟦X⟧⟦X⟧ 1 0
      (eta R^n * coeff d (convertPhases R g)))) =
      if n = 1 then -coeff j (coeff d
        (Face.one.project (RingHom.id (A R)) 1 g)) else 0 := by
  rw [← AddMonoidAlgebra.sum_coeff_single g]
  simp only [map_finsuppSum,Finsupp.mul_sum]
  by_cases h : n = 1
  · rw [ite_eq_left h,← Finsupp.sum_neg]
    apply Finsupp.sum_congr
    intro e he
    rw [marked_single e _ n j d (hg e he),ite_eq_left h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro e he
    exact (marked_single e (g.coeff e) n j d (hg e he)).trans (ite_eq_right h)

theorem test_two (F : First (A R)) (hF : Low F) (j : ℕ) :
    coeff 1 (coeff j (Pole.test R⟦X⟧⟦X⟧ 1 0 (coeff 2 (gradeHom R F)))) =
      -coeff j (coeff 1 (Face.one.project (RingHom.id (A R)) 1 (coeff 1 F))) := by
  have h₀ := test_term _ (hF 0) j 2
  have h₁ := test_term _ (hF 1) j 1
  have h₂ := test_term _ (hF 2) j 0
  simp only [pow_zero,one_mul,pow_one] at h₀ h₁
  rw [gradeHom_two]
  simp only [map_add,h₀,h₁,h₂]
  simp

end Turns.ReversalMixed.Phase.Explicit
