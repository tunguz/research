import Turns.WalkBlock
import Turns.Matches

/-!
# Independent changes of basis at each ray

Group the walk recurrence by its intermediate ray. At every displacement the
intermediate changes of basis cancel, leaving only the two endpoint factors.
Taking a trace at each ray then removes these factors as well.
-/

noncomputable section

namespace Turns.Walk

open Matrix

variable {R : Type*} [CommRing R]

/-- Change bases independently on all six rays. The turn blocks may be singular. -/
def gauge (G : Ray → (Mat R)ˣ) (T : Blocks R) : Blocks R :=
  fun u v => ↑(G u)⁻¹ * T u v * ↑(G v)

theorem walkBlock_gauge (G : Ray → (Mat R)ˣ) (T : Blocks R) (n : ℕ) (u v : Ray) (p : Site) :
    walkBlock (gauge G T) n u v p =
      ↑(G u)⁻¹ * walkBlock T n u v p * ↑(G v) := by
  induction n generalizing u p with
  | zero =>
    rw [walkBlock_zero, walkBlock_zero]
    split
    · rename_i h
      rw [h.1, mul_one, Units.inv_mul]
    · rw [mul_zero, zero_mul]
  | succ n ih =>
    rw [walkBlock_succ, walkBlock_succ, Finset.mul_sum, Finset.sum_mul]
    simp only [ih, gauge, mul_assoc, Units.mul_inv_cancel_left]

/-- Invariance holds coefficientwise for the whole Laurent trace. -/
theorem trace_symbol_pow_gauge (G : Ray → (Mat R)ˣ) (T : Blocks R) (n : ℕ) :
    (symbol (gauge G T) ^ n).trace = (symbol T ^ n).trace := by
  have h (B : Blocks R) (p : Site) :
      (symbol B ^ n).trace.coeff p = ∑ u, (walkBlock B n u u p).trace := by
    unfold Matrix.trace
    rw [coeff_at_sum, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, walks_eq, walkBlock, Matrix.of_apply]
  ext p
  simp only [h, walkBlock_gauge, Matrix.trace_units_conj']

theorem moment_gauge (G : Ray → (Mat R)ˣ) (T : Blocks R) (n : ℕ) :
    moment (gauge G T) n = moment T n := by
  rw [moment, trace_symbol_pow_gauge, moment]

theorem matches_gauge_iff [Algebra ℚ R] (G : Ray → (Mat R)ˣ) (f : ℕ → ℚ) (l : R)
    (T : Blocks R) : Matches f l (gauge G T) ↔ Matches f l T := by
  simp only [Matches, moment_gauge]

end Turns.Walk
