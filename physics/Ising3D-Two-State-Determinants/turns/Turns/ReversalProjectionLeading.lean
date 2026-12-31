import Turns.ReversalProjectionFaceLog

/-!
# Equality of the leading active coefficients with the mixed fractions

These are identities of entire power series. In particular the first and
second active sectors are evaluated by applying the moment functional to
the original tensor logarithm, prior to reducing the Euler derivatives.
-/
noncomputable section
namespace Turns.Projection.Jet
open PowerSeries Turns.Reversal.ProjectionMoments Turns.RepeatDegree
open Face

variable {k : Type*} [CommRing k]
  {f : Phases (Scale.Base k)}

theorem active_one (h : Bounded f 1) :
    Scale.cc k (active (omegaSeries k⟦X⟧) (xi k⟦X⟧) f 1) =
      -Face.one.project (Scale.cc k) 1 f := by
  simp only [active,show 1 ≤ 1 from le_rfl,ite_true,ite_eq_right (by decide : ¬2 ≤ 1),
    ite_eq_right (by decide : ¬3 ≤ 1),Turns.Reversal.ProjectionMoments.project,map_finsuppSum]
  change _ = -(f.coeff.sum fun e x => if one.pick 1 e then Scale.cc k x else 0)
  rw [← Finsupp.sum_neg]
  apply Finsupp.sum_congr
  intro e he
  have hb := h e he
  unfold cost at hb
  have hp : one.pick 1 e ↔ e.1 < 0 := by simp only [pick]; omega
  by_cases hn : e.1 < 0 <;>
    simp [xi_eq,hn,hp,map_mul,Scale.cc_omega]

theorem active_two (h : Bounded f 2) :
    Scale.cc k (active (omegaSeries k⟦X⟧) (xi k⟦X⟧) f 2) =
      both.project (Scale.cc k) 2 f - left.project (Scale.cc k) 2 f -
        right.project (Scale.cc k) 2 f := by
  simp only [active,show 1 ≤ 2 by decide,show 2 ≤ 2 from le_rfl,ite_true,
    ite_eq_right (by decide : ¬3 ≤ 2),Turns.Reversal.ProjectionMoments.project,map_finsuppSum]
  change _ = (f.coeff.sum fun e x => if both.pick 2 e then Scale.cc k x else 0) -
    (f.coeff.sum fun e x => if left.pick 2 e then Scale.cc k x else 0) -
    (f.coeff.sum fun e x => if right.pick 2 e then Scale.cc k x else 0)
  rw [← Finsupp.sum_sub,← Finsupp.sum_sub]
  apply Finsupp.sum_congr
  intro e he
  have hb := h e he
  unfold cost at hb
  simp only [pick,xi_eq,map_mul,Scale.cc_omega]
  split_ifs <;> first | omega | simp [Scale.cc_omega]

variable [Algebra ℚ k] (D : Input (Scale.Base k))

/-- [t^m]J_m at a₀ = ρ = 0, as a series in the thermal variable. -/
def jet (m : ℕ) : k⟦X⟧ := mk fun n => Scale.J D m (n : ℤ) 0 m

theorem jet_coeff (m n : ℕ) :
    coeff n (jet D m) = Scale.cc k (active (omegaSeries k⟦X⟧) (xi k⟦X⟧)
      (coeff m (coeff n (logOf D.quotient))) m) := by
  simp [jet,Scale.J,Scale.evaluate,Scale.part,Scale.cc]

theorem jet_one : jet D 1 = -coeff 1 (one.faceLog (Scale.cc k) D) := by
  ext1 n
  rw [jet_coeff,active_one (D.log_bound n 1),map_neg,faceLog,coeff_transpose,
    push_coeff,lower_coeff]

theorem jet_two :
    jet D 2 = coeff 2 (both.faceLog (Scale.cc k) D) -
      coeff 2 (left.faceLog (Scale.cc k) D) - coeff 2 (right.faceLog (Scale.cc k) D) := by
  ext1 n
  simp only [jet_coeff,active_two (D.log_bound n 2),map_sub,faceLog,coeff_transpose,
    push_coeff,lower_coeff]

open scoped Polynomial
open Turns.Decay.PoleGroup

theorem linear_coeff (M B p E q : k) :
    jet (Scale.data M B p E q 0) 1 * ↑(Decay.PoleGroup.factor M) =
      (↑(-(Polynomial.X*Polynomial.C p - Polynomial.C (2*E)*Polynomial.X^2) : k[X]) :
        k⟦X⟧) := by
  let Δ := Scale.data M B p E q 0
  have h := Face.first (Scale.cc k) Δ (by simp [Δ,Scale.cc,Scale.data])
    (by simp [Δ,Scale.cc,Scale.data]) (by simp [Δ,Scale.cc,Scale.data])
  rw [jet_one,neg_mul]
  simpa only [Δ,Scale.cc,Scale.data,RingHom.comp_apply,constantCoeff_C,Decay.PoleGroup.factor,
    Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,
    Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_one,map_mul,map_ofNat (C : k →+* k⟦X⟧)] using congrArg Neg.neg h

theorem square_coeff [Field K] [CharZero K] (M B p E q : K) :
    jet (Scale.data M B p E q 0) 2 * ↑((Decay.PoleGroup.factor (M-B)*Decay.PoleGroup.factor (M+B))^2 : K[X]) =
      (↑(-Polynomial.X^2 * numerator M B p E q ^2 : K[X]) : K⟦X⟧) := by
  let Δ := Scale.data M B p E q 0
  have h := Face.mixed (Scale.cc K) Δ (by simp [Δ,Scale.cc,Scale.data])
    (by simp [Δ,Scale.cc,Scale.data]) (by simp [Δ,Scale.cc,Scale.data])
  rw [jet_two]
  simp only [Δ,Scale.cc,Scale.data,RingHom.comp_apply,constantCoeff_C,Decay.PoleGroup.factor,r₀,numerator,
    Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_pow,
    Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_one,Polynomial.coe_add,map_mul,map_add,map_sub] at h ⊢
  rw [h]
  ring

end Turns.Projection.Jet
