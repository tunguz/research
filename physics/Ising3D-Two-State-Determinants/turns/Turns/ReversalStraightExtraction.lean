import Turns.ReversalStraightAxis
import Turns.ReversalStraightEnd

/-!
# Extracting the initial forms from marked logarithms

The outer variable records weight, the inner variable is τ. The full
regular numerators of the paired moments are retained. Extraction at
the prescribed weight forces their constant terms, since the power of
the shift already supplies the entire required degree in τ.
-/
noncomputable section
namespace Turns.Reversal.Straight.Axis
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

/-- Numerator in the coordinate τ=1-x, at positive ray multiplicity j. -/
def regular (j : ℕ) : K⟦X⟧ :=
  (((inverse_moment (K := K) (j-1)).choose.comp (1 - Polynomial.X)) : Polynomial K)

theorem regular_const (j : ℕ) (hj : 0 < j) :
    constantCoeff (regular j : K⟦X⟧) = (lead j : K) := by
  rw [regular, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, (inverse_moment (K := K) (j-1)).choose_spec.2, Nat.sub_add_cancel hj]

/-- X is the outer grading variable. The inner X in C (C B * X) is τ. -/
def weighted {R : Type*} [CommRing R] (V B : R) : R⟦X⟧⟦X⟧ :=
  (C (C B * X) + C (C V) * X) * X

omit [CharZero K] in
theorem extract {n j : ℕ} (hl : n ≤ 2*j) (hu : j ≤ n) (V B : K) (M : K⟦X⟧) :
    coeff (4*j-2*n) (M * coeff (2*n) ((weighted V B)^(2*j))) =
    constantCoeff M * coeff (4*j-2*n) ((C V + C B * X)^(2*j)) := by
  rw [weighted, mul_pow, coeff_mul_X_pow', ite_eq_left (by omega : 2*j ≤ 2*n),
    shift_coeff, show 2*j-(2*n-2*j)=4*j-2*n by omega,
    Nat.choose_symm_of_eq_add (by omega : 2*j = (2*n-2*j)+(4*j-2*n))]
  rw [mul_pow (C B) X, ← mul_assoc, ← mul_assoc, coeff_mul_natCast, ← mul_assoc, coeff_mul_X_pow',
    ite_eq_left (le_refl _), Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  rw [shift_coeff,show 2*j-(4*j-2*n)=2*n-2*j by omega]
  simp only [map_mul,map_pow,constantCoeff_C]
  ring

/-- One logarithm term of the marked pair, including its full numerator. -/
def paired (j n : ℕ) (V B : K) :=
  coeff (4*j-2*n) ((regular j)^2 * coeff (2*n) ((weighted V B)^(2*j))) / (j : K)

theorem paired_eq {n j : ℕ} (hn : 0 < n) (hl : n ≤ 2*j) (hu : j ≤ n) (V B : K) :
    paired j n V B = logTerm j n V B := by
  rw [paired,extract hl hu, map_pow,regular_const j (by omega),logTerm]
  ring

theorem paired_zero {n j : ℕ} (h : n < j) (V B : K) : paired j n V B = 0 := by
  rw [paired,weighted,mul_pow,coeff_mul_X_pow',ite_eq_right (by omega : ¬2*j ≤ 2*n)]
  simp

def markedTwo (n : ℕ) (V B : K) :=
  -(∑ j ∈ Finset.range (n+1), if n ≤ 2*j then paired j n V B else 0)

theorem markedTwo_eq {n : ℕ} (hn : 0 < n) (V B : K) :
    markedTwo n V B = twoForm n V B := by
  rw [markedTwo,twoForm_log hn]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  split
  next h => exact paired_eq hn h (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) V B
  next => rfl

/-- Single marked axis. The powers are the three partner evaluations.
The multiplicities are taken before division by three. -/
def markedOne (n : ℕ) (D e : K) :=
  let F := fun k : K => coeff 0 ((regular n) * C ((D-k*e)^n))
  (-1 : K)^(n+1) * (3*F 0 + 6*2*(F 1 - F 0) + 12*(F 2-2*F 1+F 0)) / (3*n)

theorem markedOne_eq {n : ℕ} (hn : 0 < n) (D e : K) :
    markedOne n D e = oneForm n D e := by
  rw [oneForm_log hn,markedOne]
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_C,
    regular_const n hn,partner]
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

end Turns.Reversal.Straight.Axis

namespace Turns.Reversal.Straight
noncomputable section
variable {K : Type*} [NormedField K] [CharZero K] {x : Point K} {P : Exp → ℕ → K}

/-- An interface for the marked-axis expansion before evaluating any
of the ray moments or extracting the shift coefficients. -/
structure MarkedExpansion (x : Point K) (P : Exp → ℕ → K) : Prop where
  support : ∀ d k, Selected k → P d k ≠ 0 → Supported d k
  single : ∀ n : ℕ, n = 1 ∨ n = 4 →
    initial x P false (2*n-1) (2*n) = Axis.markedOne n (x 0) (x 1)
  pair : ∀ n : ℕ, n = 2 ∨ n = 6 →
    initial x P true (2*n-2) (2*n) = Axis.markedTwo n (x 2) (x 3)

theorem MarkedExpansion.slices (h : MarkedExpansion x P) : FourSlices x P :=
  ⟨h.support,
   (h.single 1 (.inl rfl)).trans (Axis.markedOne_eq (by decide) _ _),
   (h.single 4 (.inr rfl)).trans (Axis.markedOne_eq (by decide) _ _),
   (h.pair 2 (.inl rfl)).trans (Axis.markedTwo_eq (by decide) _ _),
   (h.pair 6 (.inr rfl)).trans (Axis.markedTwo_eq (by decide) _ _)⟩

end
end Turns.Reversal.Straight
