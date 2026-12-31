import Turns.ReversalPolesFluxBasic
import Turns.ReversalPolesFluxMul

/-! # Products and powers of Laurent coefficients at a prescribed cost -/
noncomputable section
namespace Turns.Reversal.Straight.Flux
variable {A : Type*} [CommRing A] {f g : Graded A} {n m k : ℤ}

theorem At.pow (h : At n f) (d : ℕ) : At (n*d) (f^d) := by
  induction d with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; exact At.one
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

theorem At.pow_zero (h : At 0 f) (d : ℕ) : At 0 (f^d) := by
  simpa only [zero_mul] using h.pow d

theorem At.mul_le (hf : At n f) (hg : At m g) (h : k ≤ n+m) : At k (f*g) :=
  (hf.mul hg).mono h

theorem At.prod {ι : Type*} {s : Finset ι} {p : ι → Graded A} {c : ι → ℤ}
    (hp : ∀ i ∈ s, At (c i) (p i)) : At (∑ i ∈ s, c i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact At.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self ..)).mul
      (ih (fun i hi => hp i (Finset.mem_insert_of_mem hi)))

theorem At.coeff_eq_zero (h : At n f) (j : ℕ) (i : ℤ) (hi : i + 4*j < n) :
    (PowerSeries.coeff j f).coeff i = 0 := h j i hi

end Turns.Reversal.Straight.Flux
