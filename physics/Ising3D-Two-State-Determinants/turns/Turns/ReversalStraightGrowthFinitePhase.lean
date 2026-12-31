import Turns.ReversalStraightGrowthLeading
import Turns.ReversalStraightGrowthFiniteSum
import Turns.ReversalStraightGrowthPhaseTransfer

/-! # The finite tensor moments agree with the signed Laurent projection -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset ProjectionMoments Boundary
variable {K A : Type*} [CommRing K] [CommRing A]

theorem finite_phase (φ : K →+* A) (p E c r : A) (m n : ℕ) (hm : m ≤ 3)
    (s : Finset Index) (f : MvPolynomial (Fin 16) K) (hf : f.coeff.support ⊆ s) :
    (∑ d ∈ top n, φ (∑ u ∈ s, ∑ t ∈ window d,
      if index u t = d ∧ activeCount m t = 0 then
        ((∏ j, phaseWeight m u t j : ℤ):K) * f.coeff u else 0) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    active (Active.w A) (Active.z A) (origin (2*n) (phaseHom φ p E c r m f)) m :=
  finite_extend φ p E c r m n s f hf (phase_monomial φ p E c r m n hm)



theorem finite_projected (φ : K →+* A) (p E c r : A) (m n : ℕ) (hm : m ≤ 3)
    (k : Exp → ℕ) (f : Ring K) (h : Good f) (hk : ∀ d ∈ top n, needed d f ≤ k d) :
    (∑ d ∈ top n, φ (head (n+k d) (projected (k d) m d f)) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    active (Active.w A) (Active.z A) (origin (2*n) (phaseHom φ p E c r m (leading K f))) m := by
  refine Eq.trans ?_ (finite_phase φ p E c r m n hm _ _ (leading_support f))
  refine sum_congr rfl fun d hd => ?_
  have he : n + k d = main d + k d := congrArg (· + k d) (mem_top.mp hd).1.symm
  rw [he,head_projected h d (hk d hd)]



/-- All four active sectors, with the same inverse and logarithm cutoff. -/
theorem finite_numerator [Algebra ℚ K] (φ : K →+* A) (p E c r : A) (n N : ℕ) :
    (∑ d ∈ top n, φ (head (n + depth K d N) (numerator K d N)) *
      (p^(d 0)*E^(d 1)*c^(d 2)*(r^2)^(d 5))) =
    ∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):A) *
      active (Active.w A) (Active.z A)
        (origin (2*n) (phaseHom φ p E c r m (leading K (logarithm K m N)))) m := by
  simp only [numerator,head_sum,head_scale,map_sum,map_mul,map_natCast φ,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ 3 := Nat.le_of_lt_succ (mem_range.mp hm)
  have hk : ∀ d ∈ top n, needed d (logarithm K m N) ≤ depth K d N :=
    fun d _ => le_sup (f := fun i => needed d (logarithm K i N)) hm
  rw [← finite_projected φ p E c r m n hm' _ _ (Good.logarithm m N) hk,mul_sum]
  exact sum_congr rfl fun d _ => mul_assoc _ _ _

end Turns.Reversal.Straight.Infinity.Jet
