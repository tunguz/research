import Turns.ReversalRepeatScaled
import Turns.ReversalTripleFinal

/-!
# The three deviations on the repeated-root chart cannot all vanish

A single homogeneous identity handles both the vanishing and nonvanishing
turn trace. The walk computation is on a representative of the nine
invariants, with a common factor of two to make the entries integral.
It applies to all original triples with these invariants.
-/
noncomputable section
namespace Turns.Reversal.Poles
open Walk ReversalTriple.Exact

private theorem det_difference {K : Type*} [Field K] (A W : Mat K) :
    (A-W).det = A.det + W.det - A.trace*W.trace + (A*W).trace := by
  simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

section Algebra

variable {K : Type*} [Field K] [CharZero K]

theorem repeated_residual {A B W : Mat K} {u b : K} (ha : A.trace-1 = u)
    (hb : B.trace = b) (hdiff : A.trace - W.trace = 2)
    (hdet : (A-W).det = 1) (hr : (W^2).trace = 0)
    (hd : A.det = u) (he : B.det = 0) (hg : (A*B).trace = u*b) :
    coords A B W = ReversalTriple.Exact.residual u b (2*((B*W).trace - u*b)) := by
  have ha' : A.trace = 1 + u := by linear_combination ha
  have hw : W.trace = u-1 := by linear_combination ha - hdiff
  have hf : W.det = (u-1)^2/2 := by
    rw [← det_reversal hr, hw]
    ring
  have hh : (A*W).trace = (u^2-1)/2 := by
    rw [det_difference, hd, hf, hw, ha'] at hdet
    linear_combination hdet
  funext i
  fin_cases i <;> simp [coords, ReversalTriple.Exact.residual, ha', hb, hw, hd, he, hf, hg, hh]

end Algebra

variable {Q : ℚ} {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    (x : RepeatScaled Q K)

theorem RepeatScaled.triple_coords
    (hp : x.D-x.M = 0) (he : x.E = 0) (hq : x.G-x.ρ*x.M*x.B = 0) :
    coords x.U x.V x.W = ReversalTriple.Exact.residual ((x.ρ : K)*x.M) ((x.ρ : K)*x.B)
      (2*((x.V*x.W).trace - ((x.ρ : K)*x.M)*((x.ρ : K)*x.B))) := by
  apply repeated_residual x.a x.b x.diff x.det x.rows.reversal
  · rw [x.d, sub_eq_zero.mp hp]
  · rw [x.e, he]
    exact mul_zero _
  · rw [x.g, sub_eq_zero.mp hq]
    change (x.ρ : K) * ((x.ρ : K) * x.M * x.B) = _
    ring

/-- Only pressure rows at orders two through twelve are needed. -/
theorem RepeatScaled.pEq_ne (hq : Q ≠ 0) :
    x.D-x.M ≠ 0 ∨ x.E ≠ 0 ∨ x.G-x.ρ*x.M*x.B ≠ 0 := by
  by_contra! h
  exact no_residual_rows hq x.ne x.rows (x.triple_coords h.1 h.2.1 h.2.2)

end Turns.Reversal.Poles
