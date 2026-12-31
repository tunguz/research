import Turns.ReversalProjectionRows
import Turns.ReversalMixedPhaseTwist

/-!
# First moment of the inactive phases

The first moment of an inactive monomial of exponent j is j². Under the
substitution V = 1-W this is twice the quadratic W-coefficient minus
the linear one. The active monomial contributes its own first moment.
-/
noncomputable section
namespace Turns.ReversalMixed.Phase
open PowerSeries Turns.Reversal.ProjectionMoments Turns.Projection.Jet
open Pole.Explicit Turns.RepeatDegree
variable {R : Type*} [CommRing R]

def score (R : Type*) [CommRing R] : R⟦X⟧ →+ R where
  toFun f := 2 * coeff 2 f - coeff 1 f
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; ring

theorem score_pow (x : R) (j : ℕ) :
    score R (C x * (1-X)^j) = x*(j:R)^2 := by
  have H : ∀ j : ℕ, constantCoeff ((1-X : R⟦X⟧)^j) = 1 ∧
      coeff 1 ((1-X : R⟦X⟧)^j) = -(j:R) ∧
      2 * coeff 2 ((1-X : R⟦X⟧)^j) = (j:R)^2-(j:R) := by
    intro n
    induction n with
    | zero => simp [coeff_one]
    | succ i hi =>
      rw [pow_succ,mul_sub,mul_one,map_sub,map_mul,constantCoeff_X,
        map_sub,map_sub,coeff_succ_mul_X,coeff_succ_mul_X,coeff_zero_eq_constantCoeff_apply,
        hi.1,hi.2.1,Nat.cast_succ]
      refine ⟨by ring, by ring, ?_⟩
      linear_combination hi.2.2
  change 2 * coeff 2 (C x * (1-X)^j) - coeff 1 (C x * (1-X)^j) = _
  rw [coeff_C_mul,coeff_C_mul,(H j).2.1]
  linear_combination x*(H j).2.2

theorem score_U (x : R) (j : ℤ) (hj : 0 ≤ j) :
    score R (C x * ↑((FaceTwist.left R).U ^ j)) = x*(j:R)^2 := by
  lift j to ℕ using hj
  rw [zpow_natCast,Units.val_pow_eq_pow_val,Int.cast_natCast]
  exact score_pow x j

def free (R : Type*) [CommRing R] : A R →+* A R := C.comp constantCoeff

theorem fixed [Algebra ℚ R] (M B P E Q : R) (n m : ℕ) (e : Exponents) :
    let f := coeff m (coeff n (logOf (Pole.graded (family M B 0 0 P E Q))))
    C (constantCoeff (f.coeff e)) = f.coeff e := by
  let Δ := family M B 0 0 P E Q
  have h : change (sm (free R)) Δ = Δ := by
    simp [Δ,change,sm,free,family,val]
  have hg : twice (pm (free R)) (logOf (Pole.graded Δ)) = logOf (Pole.graded Δ) := by
    rw [twice,sm,← log_map _ _ (Pole.graded_constant _)]
    rw [graded_map,h]
  have hc := congrArg (fun f => (coeff m (coeff n f)).coeff e) hg
  simp only [twice,sm,pm,coeff_map,AddMonoidAlgebra.coeff_mapRingHom] at hc
  exact hc

theorem omega₀ (j : ℤ) : constantCoeff (omegaSeries R j) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,omega_coeff]
  simp

theorem omega₁ (j : ℤ) : coeff 1 (omegaSeries R j) = (j:R)^2 := by
  rw [omega_coeff,Ring.choose_one_right]

theorem first_moment (f : Phases (A R)) (h : Bounded f 1)
    (hc : ∀ e, C (constantCoeff (f.coeff e)) = f.coeff e) :
    constantCoeff (coeff 1 (active (omegaSeries R⟦X⟧) (xi R⟦X⟧) f 1)) =
      -(Face.one.project (Scale.cc R) 1 f) -
        score R ((FaceTwist.left R).project (C.comp (Scale.cc R)) 1 f) -
        score R ((FaceTwist.right R).project (C.comp (Scale.cc R)) 1 f) := by
  simp only [active,show 1 ≤ 1 from le_rfl,ite_true,ite_eq_right (by decide : ¬2 ≤ 1),
    ite_eq_right (by decide : ¬3 ≤ 1),Turns.Reversal.ProjectionMoments.project,
    map_finsuppSum]
  change _ = -(f.coeff.sum fun e x => if Face.one.pick 1 e then Scale.cc R x else 0) -
    score R (f.coeff.sum fun e x => if Face.one.pick 1 e then C (Scale.cc R x) * (FaceTwist.left R).weight e else 0) -
    score R (f.coeff.sum fun e x => if Face.one.pick 1 e then C (Scale.cc R x) * (FaceTwist.right R).weight e else 0)
  rw [map_finsuppSum,map_finsuppSum]
  rw [← Finsupp.sum_neg,← Finsupp.sum_sub,← Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro e he
  have hb := h e he
  unfold cost at hb
  have hp : Face.one.pick 1 e ↔ e.1 < 0 := by simp only [Face.pick]; omega
  by_cases hn : e.1 < 0
  · have ht : e.1 = -1 := by omega
    have h₂ : 0 ≤ e.2.1 := by omega
    have h₃ : 0 ≤ e.2.2 := by omega
    have ha : coeff 1 (f.coeff e) = 0 := by rw [← hc e,coeff_C]; simp
    simp only [xi_eq,hn,ite_true,hp,FaceTwist.weight,
      FaceTwist.right,show (FaceTwist.left R).V = 1 by rfl,one_zpow,Units.val_one,
      mul_one,one_mul,score_U _ _ h₂,score_U _ _ h₃,coeff_one_mul,ha,map_mul,
      map_neg,map_add,map_zero,omega₀,omega₁,map_pow,map_intCast,Scale.cc,RingHom.comp_apply]
    norm_num [ht]
    ring
  · simp [xi_eq,hn,hp]

end Turns.ReversalMixed.Phase
