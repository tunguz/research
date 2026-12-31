import Turns.ReversalStraightGrowthFinite
import Turns.ReversalStraightGrowthPhase

/-! # Linear extension of the finite, signed phase calculation -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset ProjectionMoments Boundary
variable {K A : Type*} [CommRing K] [CommRing A]

/-- An additive projection is needed here; the negative-phase selector
does not respect multiplication. -/
def selector (A : Type*) [CommRing A] (m : ℕ) : Phases A →+ A where
  toFun F := active (Active.w A) (Active.z A) F m
  map_zero' := by simp [active,project]
  map_add' F G := by
    unfold active project
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

theorem finite_extend (φ : K →+* A) (p E c r : A) (m n : ℕ) (s : Finset Index)
    (f : MvPolynomial (Fin 16) K) (hf : f.coeff.support ⊆ s)
    (h : ∀ u a, active (Active.w A) (Active.z A)
        (origin (2*n) (phaseHom φ p E c r m (MvPolynomial.monomial u a))) m =
      if 2*n = 2*(u 0+u 1+u 2+u 5) + ∑ j, passive m u j ∧
          u 3=0 ∧ u 4=0 ∧ (∀ j, Even (passive m u j)) then
        φ a * (p^(u 0)*E^(u 1)*c^(u 2)*(r^2)^(u 5)) * r^(∑ j, passive m u j) *
          (∏ j, (Nat.choose (passive m u j) (passive m u j / 2) : A)) *
          (∏ j : Fin 3, if j.val < m then if u (vi j) < u (zi j) then (-1:A) else 0 else 1)
      else 0) :
    (∑ d ∈ top n, φ (∑ u ∈ s, ∑ t ∈ window d,
      if index u t = d ∧ activeCount m t = 0 then
        ((∏ j, phaseWeight m u t j : ℤ):K) * f.coeff u else 0) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    active (Active.w A) (Active.z A) (origin (2*n) (phaseHom φ p E c r m f)) m := by
  have hf' : f = ∑ u ∈ s, MvPolynomial.monomial u (f.coeff u) := by
    refine (MvPolynomial.as_sum f).trans (sum_subset hf ?_)
    intro u _ hu
    rw [Finsupp.notMem_support_iff.mp hu,map_zero]
  change _ = selector A m (origin (2*n) (phaseHom φ p E c r m f))
  conv_rhs => rw [hf',map_sum,map_sum,map_sum]
  conv_lhs =>
    arg 2
    ext d
    rw [map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  exact (finite φ p E c r m n u _).trans (h u (f.coeff u)).symm

end Turns.Reversal.Straight.Infinity.Jet
