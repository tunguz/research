import Turns.ReversalStraightFirstFacePush
import Turns.ReversalStraightFirstFaceCollapse

/-!
# The three exceptional rows at zero ρ

These statements are formal thermal series identities over an arbitrary
commutative ℚ-algebra, so B and q may themselves be indeterminates.
-/

noncomputable section
namespace Turns.Reversal.Straight.First.Face.Std
open PowerSeries ProjectionMoments ProjectionMoments.Pole RepeatDegree
open Turns.Projection
variable {R : Type*} [CommRing R] {f : Phases R⟦X⟧}

theorem omega_const (j : ℤ) : constantCoeff (omegaSeries R j) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,omega_coeff]; simp

theorem test_one (h : Bounded f 1) :
    test R 1 0 f = -Jet.Face.one.project constantCoeff 1 f := by
  change coeff 0 (project f (xi R) (omegaSeries R) (omegaSeries R)) = _
  rw [coeff_zero_eq_constantCoeff_apply,project,map_finsuppSum]
  change _ = -(f.coeff.sum fun e x => if Jet.Face.one.pick 1 e then constantCoeff x else 0)
  rw [← Finsupp.sum_neg]
  refine Finsupp.sum_congr fun e he => ?_
  have hb := h e he
  unfold cost at hb
  have hp : Jet.Face.one.pick 1 e ↔ e.1 < 0 := by simp only [Jet.Face.pick]; omega
  by_cases hn : e.1 < 0 <;> simp [xi_eq, hn, hp, omega_const]

theorem test_two (h : Bounded f 2) :
    test R 2 0 f = Jet.Face.both.project constantCoeff 2 f -
      Jet.Face.left.project constantCoeff 2 f - Jet.Face.right.project constantCoeff 2 f := by
  change coeff 0 (project f (xi R) (xi R) (omegaSeries R)) = _
  rw [coeff_zero_eq_constantCoeff_apply,project,map_finsuppSum]
  change _ = (f.coeff.sum fun e x => if Jet.Face.both.pick 2 e then constantCoeff x else 0) -
    (f.coeff.sum fun e x => if Jet.Face.left.pick 2 e then constantCoeff x else 0) -
    (f.coeff.sum fun e x => if Jet.Face.right.pick 2 e then constantCoeff x else 0)
  rw [← Finsupp.sum_sub, ← Finsupp.sum_sub]
  refine Finsupp.sum_congr fun e he => ?_
  have hb := h e he
  unfold cost at hb
  simp only [Jet.Face.pick,xi_eq,map_mul,omega_const]
  split_ifs <;> first | omega | simp [omega_const]

variable [Algebra ℚ R] (p E B q : R)

theorem push_log (m : Jet.Face) :
    m.push constantCoeff (logOf (determinant p E 0 B q)) =
      m.push (Scale.cc R) (logOf (Scale.data 1 B p E q 0).quotient) := by
  let D := Scale.data 1 B p E q 0
  have h := view_det m p E B q
  rw [m.push_log _ h.good (constant _ _ _ _ _),m.push_log _ D.quotient_good D.quotient_constant,
    h.push,m.push_quotient (Scale.cc R) D (by simp [D,Scale.data,Scale.cc])
      (by simp [D,Scale.data,Scale.cc]) (by simp [D,Scale.data,Scale.cc])]
  simp [D,Scale.data,Scale.cc]

theorem one_jet : row p E 0 B q 1 0 1 = Jet.jet (Scale.data 1 B p E q 0) 1 := by
  rw [Jet.jet_one,Jet.Face.faceLog,← push_log]
  ext1 j
  rw [row_coeff,test_one ((nice _ _ _ _ _).good.log (constant _ _ _ _ _) j 1),map_neg,
    coeff_transpose,Jet.Face.push_coeff,Jet.Face.lower_coeff]

theorem two_jet : row p E 0 B q 2 0 2 = Jet.jet (Scale.data 1 B p E q 0) 2 := by
  rw [Jet.jet_two]
  simp only [Jet.Face.faceLog,← push_log]
  ext1 j
  rw [row_coeff,test_two ((nice _ _ _ _ _).good.log (constant _ _ _ _ _) j 2)]
  simp only [map_sub,coeff_transpose,Jet.Face.push_coeff,Jet.Face.lower_coeff]

theorem linear :
    total p E 0 B q 0 1 * (1-X) = -(X*C p - 2*C E*X^2) := by
  rw [total_one,one_jet]
  have h := Jet.linear_coeff 1 B p E q
  simp [Decay.PoleGroup.factor] at h
  rw [h,map_ofNat]
  ring

theorem qB : total 0 0 0 B q 0 1 = 0 := by
  rw [total_one,quiet _ _ _ (by decide)]

theorem square :
    total 0 0 0 0 q 0 2 * (1-X)^2 = -2*X^2*C q^2 := by
  rw [total_two,quiet _ _ _ (by decide),zero_add,two_jet,Jet.jet_two]
  let D := Scale.data 1 0 0 0 q 0
  have h := Jet.Face.mixed (Scale.cc R) D (by simp [D,Scale.data,Scale.cc])
    (by simp [D,Scale.data,Scale.cc]) (by simp [D,Scale.data,Scale.cc])
  simp only [D,Scale.data,Scale.cc,RingHom.comp_apply,constantCoeff_C,Jet.r₀,
    map_one,map_zero,sub_zero,add_zero,one_mul,zero_mul,zero_sub] at h ⊢
  have hu : IsUnit ((1-X : R⟦X⟧)^2) :=
    (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1-X : R⟦X⟧)))).pow 2
  apply hu.mul_right_cancel
  linear_combination 2 * h

end Turns.Reversal.Straight.First.Face.Std

