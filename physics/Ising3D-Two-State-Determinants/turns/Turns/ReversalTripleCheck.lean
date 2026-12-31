import Turns.ReversalTripleBase
import Turns.ReversalTripleCofactors
import Turns.AxisCheck
import Turns.Residue

/-!
# Weighted homogeneous certificate for the repeated-root locus

Check the integer identity before cancelling its common denominator.
The variables u, b, η, ξ have weights 1, 1, 2, 2. No assumptions about
nonvanishing of the first three variables are needed.
-/

namespace Turns.ReversalTriple.Exact

open MvPolynomial
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def G (n : ℕ) : Sparse.Poly :=
  L n ++ Sparse.mono (powers 0 0 0 (n/2-2), -Residue.pressure n) C4

theorem generator (n : ℕ) :
    Sparse.ev (G n) = Sparse.ev (L n) - (Residue.pressure n : Axis.Poly) *
      X .z ^ (n/2-2) * Sparse.ev C4 := by
  simp [G, Sparse.ev_append, Sparse.ev_mono, Sparse.evTerm, powers, sub_eq_add_neg]

def rows : List (Sparse.Poly × Sparse.Poly) :=
  [(G 6, W6), (G 8, W8), (G 10, W10), (G 12, W12)]

def exponent : ℕ := 6

def difference : Sparse.Poly :=
  Sparse.combination rows ++ Sparse.scale (-den) (Sparse.pwr C4 exponent)

private theorem checked : Sparse.zero difference = true := by decide +kernel

theorem combination :
    Sparse.ev (Sparse.combination rows) = (den : Axis.Poly) * Sparse.ev C4 ^ exponent := by
  have h := Sparse.ev_zero _ checked
  rw [difference, Sparse.ev_append, Sparse.ev_scale, Sparse.ev_pwr, Int.cast_neg,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

theorem certificate :
    Sparse.ev C4 ^ exponent ∈ Ideal.span {f | ∃ n ∈ higher, f = Sparse.ev (G n)} := by
  apply Sparse.cancel (show den ≠ 0 by decide +kernel)
  rw [← combination]
  apply Sparse.combination_mem
  rintro a ha
  apply Ideal.subset_span
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩

end Turns.ReversalTriple.Exact
