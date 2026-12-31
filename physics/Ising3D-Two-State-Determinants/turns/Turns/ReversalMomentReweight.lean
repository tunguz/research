import Turns.ReversalMomentBound
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# Restoring powers of χ in the one-axis root

This homogeneous identity is independent of the topology used on
the coefficient ring. The inactive functional only needs to be
linear over the scalar embedding.
-/

noncomputable section
namespace Turns.ReversalMoment
open Finset

variable {K R : Type*} [NormedField K] [CommRing R] {A : Root R}
    {L : R →+ K} {μ η : ℝ}

def Root.scale (A : Root R) (ι : K →+* R) (χ : K) : Root R :=
  ⟨ι (χ^2) * A.a₀, ι χ * A.a₁, A.a₂⟩

theorem Bound.scale (hb : Bound A L 1 μ η)
    (ι : K →+* R) (hl : ∀ z a, L (ι z*a) = z*L a) (χ : K) :
    Bound (A.scale ι χ) L ‖χ‖ μ η := by
  intro u v w
  have h : (A.scale ι χ).a₀^u * (A.scale ι χ).a₁^v * (A.scale ι χ).a₂^w =
      ι (χ^(2*u+v)) * (A.a₀^u * A.a₁^v * A.a₂^w) := by
    simp only [Root.scale,pow_add,pow_mul,map_mul,map_pow,mul_pow]
    ring
  rw [h,hl,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_pow,one_mul] using hb u v w)
    (by positivity)

theorem Root.scale_term (A : Root R) (ι : K →+* R) (χ : K) {j r u k : ℕ}
    (hr : r ≤ j) (hu : u ≤ r) (hk : 2*j = k+1+(r+u)) :
    (A.scale ι χ).term j r u = ι (χ^(k+1)) * A.term j r u := by
  have h : k+1 = 2*(j-r)+(r-u) := by omega
  rw [h]
  simp only [Root.term,Root.scale,pow_add,pow_mul,map_mul,map_pow,mul_pow]
  ring

theorem scale_lowerRow (A : Root R) (ι : K →+* R) (hl : ∀ z a, L (ι z*a) = z*L a)
    (χ : K) (k h : ℕ) :
    lowerRow (A.scale ι χ) L k h = χ^(k+1)*lowerRow A L k h := by
  rw [lowerRow_explicit,lowerRow_explicit]
  dsimp only
  rw [mul_left_comm (χ^(k+1))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  split
  · rename_i ht
    rw [Root.scale_term A ι χ (Nat.le_of_lt_succ (mem_range.mp hr))
      (Nat.le_of_lt_succ (mem_range.mp hu)) ht,hl]
    ring
  · rw [mul_zero]

theorem scale_lower (A : Root R) (ι : K →+* R) (hl : ∀ z a, L (ι z*a) = z*L a)
    (χ : K) (k : ℕ) :
    lower (A.scale ι χ) L k = χ^(k+1)*lower A L k := by
  rw [lower,lower,← tsum_mul_left]
  exact tsum_congr fun h => scale_lowerRow A ι hl χ k h

end Turns.ReversalMoment
