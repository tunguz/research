import Turns.ReversalMixedPhaseExplicit
import Turns.ReversalMixedPhaseLift

/-!
# The order-two phase input in the mixed fixed point system

The thermal pole extraction actually gives a single integral polynomial
valid for all arguments, without approximation or residue restrictions.
At P = 2, the implicit variation on the two inactive axes determines
its quadratic term after reduction.
-/
noncomputable section
namespace Turns.ReversalMixed

namespace Phase
open Reversal.Poles Decay.PoleGroup

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem principal (h₃ : ‖(3:K)‖ < 1) (x y z : integers K) :
    (Match.readings K h₃).second (0,1,0) x y z = s₁ (1+z) (2+y) (1+x) := by
  let B := 1+z
  let P := 2+y
  let Q := 1+x
  let G := Match.g₁ K
  have hp : factor 1 ∈ G.pole := factor_mem residue unit_lift one_ne_zero (map_one _)
  obtain ⟨f,hf,he⟩ := lift (integers K).subtype (integers K).subtype_injective B P Q
    (assemble _ _ _ (Explicit.br_eq ..) (Explicit.ba_eq ..))
  have ht := combination_test G hp B P Q f hf
  dsimp only [Match.readings,Match.l₂]
  rw [he]
  linear_combination Match.half h₃ * ht -
    (PowerSeries.coeff 1 (G.test (PowerSeries.X * PowerSeries.derivative f)) -
      s₁ B P Q) * Match.half_eq h₃

end Phase

namespace Implicit
open Polynomial Reversal.Poles

variable {R k : Type*} [CommRing R] [Field k]

def phasePolynomial (R : Type*) [CommRing R] : Tri R :=
  Phase.s₁ (1+C (C X)) (2+X) (1+C X)

theorem subst_phase (x y z : R) :
    subst x y z (phasePolynomial R) = Phase.s₁ (1+z) (2+y) (1+x) := by
  have hb : subst x y z (C (C X)) = z := by simp [subst]
  simp only [phasePolynomial,Phase.s₁,map_mul,map_sub,map_add,map_pow,map_ofNat,
    map_one,hb,subst_X,subst_CX]

theorem phase_red (φ : R →+* k) :
    value (red φ (phasePolynomial R)) seed 0 = Phase.s₁ (1+X) 2 (1+seed) := by
  simp [red,phasePolynomial,Phase.s₁,value]

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem phaseInput (h₃ : ‖(3:K)‖ < 1) (I : Ideal (integers K))
    (s : Set (Triple (integers K))) (_hs : s.Finite)
    (_hv : ∀ x y z, (x,y,z) ∈ s → residue x=0 ∧ residue y=0 ∧ residue z=0) :
    ∃ p : Tri (integers K), Approx I s ((Match.readings K h₃).second (0,1,0)) p ∧
      PhaseInput (value (red residue p) seed 0) := by
  refine ⟨phasePolynomial _,?_,?_⟩
  · intro x y z _
    rw [subst_phase,Phase.principal,sub_self]
    exact I.zero_mem
  · rw [phase_red]
    refine ⟨phaseJet (1+X) (1+seed),phase_cleared _ _,?_⟩
    rw [inactive_second,phase_coeff,Phase.s₁_two]
    convert dvd_zero _ using 1
    ring

end Implicit
end Turns.ReversalMixed
