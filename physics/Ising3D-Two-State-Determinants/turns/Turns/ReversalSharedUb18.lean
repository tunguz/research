import Turns.ReversalSharedUbInputsProof
import Turns.ReversalSharedUbTree

/-!
# Excluding the unit-b chart using moments through order 18

Besides the eight original equations we add the equations at orders 12
and 16 before collecting terms. This extra row detects a cancellation
that is invisible in the separate tropical conditions. The tree proves
that some row necessarily has a unique term of least valuation.

The proof permits any nonzero pressure scale, including a pole. There
is no appeal to high-order walk integrality. Zero coordinates are dealt
with in `tropicalize` by a common finite cutoff chosen after the rows.
-/

namespace Turns.Reversal.Ub
namespace Trop

private def simple (m : Lin) : Bool :=
  decide (m.f = 0 ∧ m.y = 0 ∧ 0 ≤ m.d ∧ 0 ≤ m.t ∧ 0 ≤ m.r ∧ 0 ≤ m.j ∧ 0 ≤ m.g ∧
    (0 < m.d ∨ 0 < m.t ∨ 0 < m.r ∨ 0 < m.j ∨ 0 < m.g))

private theorem simple_pos {m : Lin} {p : Pt} (hp : Pos p) (h : simple m = true) :
    0 < m.eval p := by
  obtain ⟨hd, ht, hr, hj, hg⟩ := hp
  obtain ⟨hf, hy, hd', ht', hr', hj', hg', h⟩ := of_decide_eq_true h
  simp only [Lin.eval,hf,hy,Int.cast_zero,zero_mul,add_zero]
  rcases h with h|h|h|h|h <;> positivity

private theorem target_pos {u : Lin} {p : Pt} {l : List Lin} (hp : Pos p)
    (hb : Balanced p (u::l)) (hs : l.all simple = true) : 0 < u.eval p := by
  obtain ⟨m,hm,hn,hle⟩ := hb u (List.mem_cons_self ..)
  have hmem := (List.mem_cons.mp hm).resolve_left hn
  exact (simple_pos hp (List.all_eq_true.mp hs m hmem)).trans_le hle

private theorem roots_pos {p : Pt} (hp : Pos p) (hb : ∀ l ∈ inputs, Balanced p l) :
    Positive p roots := by
  have hf := hb input4 (by simp [inputs])
  have hs := hb input18 (by simp [inputs])
  have f : 0 < Lin.eval ⟨0,0,0,0,0,1,0⟩ p :=
    target_pos hp (l := input4.tail) hf (by decide +kernel)
  have s : 0 < Lin.eval ⟨0,0,0,0,0,1,7⟩ p :=
    target_pos hp (l := input18.tail) hs (by decide +kernel)
  intro m hm
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact f | exact s | exact simple_pos hp (by decide +kernel)

end Trop

theorem no_chart18 {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {D t r j y : K} (h₃ : ‖(3:K)‖ < 1) (hd : ‖D‖ < 1) (ht : ‖t‖ < 1)
    (hr : ‖r‖ < 1) (hj : ‖j‖ < 1) (hy : y ≠ 0) (hf : row D t r j 0 ≠ 0)
    (h : ∀ k : ℕ, k ≤ 7 → row D t r j k =
      row D t r j 0 * y ^ k * (Pressure.z (2*k+4) : K)) : False := by
  obtain ⟨p,hp,hb⟩ := Trop.input_balance h₃ hd ht hr hj hy hf h
  exact Trop.root_unsat hp (Trop.roots_pos hp hb) hb

end Turns.Reversal.Ub
