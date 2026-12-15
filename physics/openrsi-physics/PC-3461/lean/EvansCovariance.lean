import EvansCoupledPath
import EvansGaugeCheck0
import EvansGaugeCheck1
import EvansGaugeCheck2
import EvansGaugeCheck3
import EvansGaugeCheck4
import EvansGaugeCheck5
import EvansGaugeCheck6
import EvansGaugeCheck7
import EvansGaugeCheck8
import EvansGaugeCheck9
import EvansGaugeCheck10
import EvansGaugeCheck11
import EvansGaugeCheck12
import EvansGaugeCheck13
import EvansGaugeCheck14
import EvansGaugeCheck15
import EvansGaugeCheck16
import EvansGaugeCheck17
import EvansGaugeCheck18
import EvansGaugeCheck19

/-! All 25 equations annihilate arbitrary radial displacement jets of the
five vector harmonics. The 20 coefficients include three derivatives of
each free function. This covers gauge vectors with nonzero radial entries. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix Finset
noncomputable section
namespace PC3461.Evans.Symbol

theorem pure_all (t : Dir) (i j : Idx) : pureCheck t i j = true := by
  fin_cases t
  · exact pure0 i j
  · exact pure1 i j
  · exact pure2 i j
  · exact pure3 i j
  · exact pure4 i j
  · exact pure5 i j
  · exact pure6 i j
  · exact pure7 i j
  · exact pure8 i j
  · exact pure9 i j
  · exact pure10 i j
  · exact pure11 i j
  · exact pure12 i j
  · exact pure13 i j
  · exact pure14 i j
  · exact pure15 i j
  · exact pure16 i j
  · exact pure17 i j
  · exact pure18 i j
  · exact pure19 i j

def mixedVacuum (R S : Response) (i j : Idx) (ε : ℝ) :=
  (mixedPath R S ε).vacuum (1/2) 4 i j

theorem gauge_zero (S : Response) (i j : Idx) :
    effect S (fun t => (lieVariation t).vacuum Along.half ⟨4,0⟩ i j) = 0 := by
  have he (t : Dir) : ((lieVariation t).vacuum Along.half ⟨4,0⟩ i j).change.val S.p = 0 :=
    Scalar.sound (pure_all t i j) _
  simp only [effect,Response.weigh,he,zero_mul,sum_const_zero,mul_zero]

theorem mixed_vacuum (R S : Response) (hp : S.p = R.p)
    (hc : constraintMatrix R.p.r R.p.w *ᵥ R.J = 0) (i j : Idx) :
    mixedVacuum R S i j 0 = 0 ∧ HasDerivAt (mixedVacuum R S i j) 0 0 := by
  have h := (both_along R S hp).vacuum i j
  refine ⟨(h.left 0).symm.trans (Scalar.sound (contractionBase i j) _),h.hd.congr_deriv ?_⟩
  rw [gauge_zero,add_zero]
  exact (R.equation_deriv i j).unique (full_vacuum R hc i j)

#print axioms pure_all
#print axioms gauge_zero
#print axioms mixed_vacuum
end PC3461.Evans.Symbol
