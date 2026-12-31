import Turns.ReversalMomentExactData
import Turns.AxisCheck
import Turns.Residue

/-!
# The residual polynomial identity at the last pole

The sparse integer combination is checked by the Lean kernel. All generators
use the same pressure normalization. The lifting argument cancels the common
denominator only after the identity has been checked over the integers.
-/

namespace Turns.ReversalMoment.Exact

open MvPolynomial
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def orders : List ℕ := [4, 6, 8, 10, 12, 14, 16]

def L : ℕ → Sparse.Poly
  | 4 => L4
  | 6 => L6
  | 8 => L8
  | 10 => L10
  | 12 => L12
  | 14 => L14
  | 16 => L16
  | _ => []

def G (n : ℕ) : Sparse.Poly :=
  L n ++ Sparse.mono (powers 0 0 0 0 (n/2-2), -Residue.pressure n) L4

def rows : List (Sparse.Poly × Sparse.Poly) :=
  [(G 6, W6), (G 8, W8), (G 10, W10), (G 12, W12), (G 14, W14), (G 16, W16)]

def difference : Sparse.Poly :=
  Sparse.combination rows ++ Sparse.scale (-den) (Sparse.pwr L4 6)

private theorem checked : Sparse.zero difference = true := by decide +kernel

theorem combination :
    Sparse.ev (Sparse.combination rows) = (den : Axis.Poly) * Sparse.ev L4 ^ 6 := by
  have h := Sparse.ev_zero _ checked
  rw [difference, Sparse.ev_append, Sparse.ev_scale, Sparse.ev_pwr, Int.cast_neg,
    neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  exact h

def higher : List ℕ := [6, 8, 10, 12, 14, 16]

theorem generator (n : ℕ) :
    Sparse.ev (G n) = Sparse.ev (L n) - (Residue.pressure n : Axis.Poly) *
      X .d ^ (n/2-2) * Sparse.ev L4 := by
  simp [G, Sparse.ev_append, Sparse.ev_mono, Sparse.evTerm, powers, sub_eq_add_neg]

theorem certificate :
    Sparse.ev L4 ^ 6 ∈ Ideal.span {f | ∃ n ∈ higher, f = Sparse.ev (G n)} := by
  apply Sparse.cancel (show den ≠ 0 by decide +kernel)
  rw [← combination]
  apply Sparse.combination_mem
  rintro a ha
  apply Ideal.subset_span
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨10, by decide, rfl⟩
  · exact ⟨12, by decide, rfl⟩
  · exact ⟨14, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩

end Turns.ReversalMoment.Exact
