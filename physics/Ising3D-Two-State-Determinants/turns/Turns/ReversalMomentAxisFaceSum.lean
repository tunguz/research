import Turns.ReversalMomentAxisFacePoly
import Turns.ReversalMomentExactTraceSum

/-!
# The full two-axis moment at weight k+2

For x=j=q=0, the projected logarithm restricted to two specified active
axes has finite support in the degree marker at each weight. Its sum is
the projected logarithm of the leading two-axis symbol. The logarithmic
divisor on both sides remains in characteristic zero at this stage.
-/

noncomputable section
namespace Turns.ReversalMoment.Cone
open PowerSeries Finset
open scoped LaurentPolynomial

variable {K : Type*} [Field K] [CharZero K]

def pairRead (K : Type*) [Field K] : FaceRing K →+ K :=
  -((LastPole.proj 0).comp (pairProj K[T;T⁻¹]))

theorem pair_sum (p e g b : K) (k : ℕ) :
    (∃ N : ℕ, ∀ m ≥ N, representative twoActive k (k+2)
      (coeff m (logOf (symbol 0 0 0 p e g b))) = 0) ∧
    (∑ᶠ m, representative twoActive k (k+2) (coeff m (logOf (symbol 0 0 0 p e g b)))) =
      LastPole.logCT p e b (2*g) (k+2) := by
  let f := actualFace K
  let F := logOf (f.reduced p e g b)
  have h (m : ℕ) :
      representative twoActive k (k+2) (coeff m (logOf (symbol 0 0 0 p e g b))) =
        pairRead K (coeff (k+2) (coeff m F)) := by
    rw [readPair_log]
    rfl
  obtain ⟨⟨N,hN⟩,hs⟩ := marker_sum (f.delta p e g b)
    (f.delta_zero _ _ _ _) (f.delta_dvd _ _ _ _) (k+2)
  rw [f.delta_coe] at hs
  simp only [f.delta_coe] at hN
  have hz : ∀ m ≥ N, coeff (k+2) (coeff m F) = 0 := hN
  refine ⟨⟨N, fun m hm => by rw [h m, hz _ hm, map_zero]⟩, ?_⟩
  have hu : ∑ m ∈ range N, coeff (k+2) (coeff m F) =
      coeff (k+2) (logOf (1 - (f.delta p e g b).eval 1)) := by
    rw [← hs, finsum_eq_sum_of_support_subset _ (s:=range N)]
    intro m hm
    exact mem_range.mpr (lt_of_not_ge (fun ge => hm (hz m ge)))
  simp only [h]
  rw [finsum_eq_sum_of_support_subset _ (s:=range N)]
  · rw [← map_sum, hu, show f = actualFace K from rfl, actual_eval]
    dsimp only [pairRead, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      LastPole.proj_apply, LastPole.logCT]
    rw [map_neg,map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
  · intro m hm
    refine mem_range.mpr (lt_of_not_ge (fun ge => hm ?_))
    dsimp only
    rw [hz m ge, map_zero]

end Turns.ReversalMoment.Cone
