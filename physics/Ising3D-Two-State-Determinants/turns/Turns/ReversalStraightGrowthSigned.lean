import Turns.ReversalStraightGrowthDetFacePhase
import Turns.ReversalStraightGrowthHead
import Turns.ReversalStraightGrowthPhase
import Turns.ReversalStraightGrowthLogAxes

/-! # Passing the active moment map through the truncated logarithm -/
noncomputable section
namespace Turns.Reversal.Straight.Infinity.Jet
open Finset PowerSeries Boundary LaurentNorm ProjectionMoments
variable {K A : Type*} [CommRing K] [CommRing A]

theorem active_nat_mul (w z : ℤ → A) (n : ℕ) (f : Phases A) (m : ℕ) :
    active w z ((n : Phases A)*f) m = (n:A)*active w z f m := by
  induction n with
  | zero => simp [active,project]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← ih]
    unfold active project
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intros; simp) (by intros; ring)

private theorem lead_sum (s : Finset ℕ) (f : ℕ → Ring K) :
    leading K (∑ i ∈ s, f i) = ∑ i ∈ s, leading K (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact map_zero (leadingHom K)
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,leading_add,ih]

private theorem lead_one_sub (m N j : ℕ) :
    leading K ((1 - adjusted K m N) ^ j) =
      (1 - leading K (adjusted K m N)) ^ j := by
  let d : good K := ⟨adjusted K m N,Good.adjusted m N⟩
  exact (map_pow (leadingHom K) (1-d) j).trans (by rw [map_sub,map_one]; rfl)

variable [Algebra ℚ K] [Algebra ℚ A] (φ : K →+* A) (p E c r : A)
theorem phase_log (m N : ℕ) :
    phaseHom φ p E c r m (leading K (logarithm K m N)) =
      ∑ j ∈ range N, constantPhase (Phases A) (C (algebraMap ℚ (Phases A) (-1/(j+1:ℚ)))) *
        (1 - phaseHom φ p E c r m (leading K (adjusted K m N))) ^ (j+1) := by
  rw [logarithm,lead_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [(Good.c (Cut.const _)).leading_mul ((Good.one.sub (Good.adjusted m N)).pow _),
    leading_c,head_const,lead_one_sub,map_mul,map_pow,map_sub,map_one,phaseHom_C,
    RingHom.map_rat_algebraMap,RingHom.map_rat_algebraMap]
  rfl

/-- The degree cutoff can depend on the bond degree. No fixed global
truncation is required. -/
theorem phase_signed_of_det {n N : ℕ} (hN : 2*n ≤ N)
    (h : ∀ m, m ≤ 3 → phaseHom φ p E c r m (leading K (adjusted K m N)) =
      change Active.phases (polyAxes r (2*p) E c m)) :
    (↑(2*n : ℕ) : A) * (∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):A) *
      active (Active.w A) (Active.z A)
        (origin (2*n) (phaseHom φ p E c r m (leading K (logarithm K m N)))) m) =
      coeff (2*n) (signed r (2*p) E c) := by
  rw [mul_sum,← axes_signed]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ 3 := Nat.le_of_lt_succ (mem_range.mp hm)
  rw [mul_left_comm,← active_nat_mul,phase_log,h m hm',log_axes _ (polyAxes_one _ _ _ _ m) m hN]

theorem phase_signed {n N : ℕ} (hn : n ≠ 0) (hN : 2*n ≤ N) :
    (↑(2*n : ℕ) : A) * (∑ m ∈ range 4, ((Nat.choose 3 m * 2^m : ℕ):A) *
      active (Active.w A) (Active.z A)
        (origin (2*n) (phaseHom φ p E c r m (leading K (logarithm K m N)))) m) =
      coeff (2*n) (signed r (2*p) E c) :=
  phase_signed_of_det φ p E c r hN fun _ hm => phase_adjusted φ p E c r hm (by omega)

end Turns.Reversal.Straight.Infinity.Jet
