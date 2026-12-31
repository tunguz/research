import Turns.ReversalPolesFluxOrder

/-!
# Reading off a homogeneous truncation

A polynomial in a grading marker is admissible when each coefficient
has filtration at least the marker degree. A zero jet through degree
N−1 then remains zero to filtration N upon evaluating the marker at one.
-/
noncomputable section
namespace Turns.Reversal.Straight.Flux
open Polynomial
variable {A : Type*} [CommRing A]

def Diagonal (p : (Graded A)[X]) : Prop := ∀ i : ℕ, At i (p.coeff i)

namespace Diagonal
variable {x : Graded A} {p q : (Graded A)[X]}

theorem scalar (h : At 0 x) : Diagonal (C x) := by
  intro i
  rw [coeff_C]
  split
  next hi => subst i; exact h
  next => exact At.zero _

theorem linear (h : At 1 x) : Diagonal (X*C x) := by
  intro i
  rw [mul_comm,coeff_C_mul_X]
  split
  next hi => subst i; exact h
  next => exact At.zero _

theorem add (h : Diagonal p) (k : Diagonal q) : Diagonal (p+q) := by
  intro i
  rw [coeff_add]; exact (h i).add (k i)

theorem sub (h : Diagonal p) (k : Diagonal q) : Diagonal (p-q) := by
  intro i
  rw [coeff_sub]; exact (h i).sub (k i)

theorem mul (h : Diagonal p) (k : Diagonal q) : Diagonal (p*q) := by
  intro i
  rw [coeff_mul]
  apply At.sum
  rintro ⟨a,b⟩ hab
  change At (i:ℤ) (p.coeff a*q.coeff b)
  have hab' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  exact (h a).mul_le (k b) (by omega)

theorem pow (h : Diagonal p) (d : ℕ) : Diagonal (p^d) := by
  induction d with
  | zero => simpa using scalar (At.one (A := A))
  | succ d ih => rw [pow_succ]; exact ih.mul h

theorem sum {ι : Type*} {s : Finset ι} {f : ι → (Graded A)[X]}
    (h : ∀ i ∈ s, Diagonal (f i)) : Diagonal (∑ i ∈ s, f i) := by
  intro i
  rw [finsetSum_coeff]
  exact At.sum (fun j hj => h j hj i)

theorem at_eval (h : Diagonal p) (N : ℕ) (hz : ∀ i < N, p.coeff i = 0) :
    At N (p.eval 1) := by
  rw [eval_eq_sum_range]
  apply At.sum
  intro i _
  rw [one_pow,mul_one]
  by_cases hi : i < N
  · rw [hz i hi]
    exact At.zero _
  · exact (h i).mono (by omega)

end Diagonal
end Turns.Reversal.Straight.Flux
