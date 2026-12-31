import Turns.ReversalRepeatFinTransChunksBase
import Turns.ReversalRepeatFinTransOutput

/-!
# Joining independently checked homogeneous projections

A checkpoint compares a projected block to a sparse polynomial in the
target variables. Additivity across blocks and a second sparse comparison
recover the projection of the original, unsplit archive.
-/

noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans

theorem checkpointSound {w : ℕ} {src : List (ℕ × ℕ)} {xs : List ℕ}
    (h : checkpoint w src xs = true) :
    all (image w 1 (Finite.traceRows src)) = Finite.polynomial xs := by
  obtain ⟨hl,hc⟩ := Bool.and_eq_true_iff.mp h
  have he := checked _ hc
  change ev (xs.map (Finite.decode output)) + all (image w 1 (Finite.traceRows src)) = 0 at he
  rw [ev_output hl] at he
  exact (neg_add_eq_zero.mp he).symm

def checkpoints (w : ℕ) : List (List (ℕ × ℕ)) → List (List ℕ) → Prop
  | [], [] => True
  | p::ps, x::xs => checkpoint w p x = true ∧ checkpoints w ps xs
  | _, _ => False

private theorem polynomial_append (a b : List ℕ) :
    Finite.polynomial (a ++ b) = Finite.polynomial a + Finite.polynomial b := by
  induction a with
  | nil => exact (zero_add _).symm
  | cons t a ih =>
    change Finite.decode Finite.mono t + Finite.polynomial (a ++ b) =
      Finite.decode Finite.mono t + Finite.polynomial a + Finite.polynomial b
    rw [ih,add_assoc]

private theorem all_append (w : ℕ) (a b : List (ℕ × ℕ)) :
    all (image w 1 (Finite.traceRows (a ++ b))) =
    all (image w 1 (Finite.traceRows a)) + all (image w 1 (Finite.traceRows b)) := by
  simp only [all,image,Finite.traceRows,List.flatMap_append,List.map_append,List.sum_append]

theorem all_images {w : ℕ} {inputs : List (List (ℕ × ℕ))} {results : List (List ℕ)}
    (h : checkpoints w inputs results) :
    all (image w 1 (Finite.traceRows inputs.flatten)) = Finite.polynomial results.flatten := by
  induction inputs generalizing results with
  | nil =>
    cases results
    · rfl
    · contradiction
  | cons p ps ih =>
    cases results with
    | nil => contradiction
    | cons x xs =>
      rw [checkpoints] at h
      rw [List.flatten_cons,List.flatten_cons,all_append,polynomial_append,checkpointSound h.1,ih h.2]

def mergeCheck (ys xs : List ℕ) : Bool :=
  xs.all (Finite.decode legal) && ys.all (Finite.decode legal) &&
    clear (collect [xs.map (Finite.decode output), xs.map (Finite.decode output),
      ys.map (Finite.decode output)])

theorem mergeSound {ys xs : List ℕ} (h : mergeCheck ys xs = true) :
    Finite.polynomial ys = Finite.polynomial xs := by
  simp only [mergeCheck,Bool.and_eq_true] at h
  have he := checked _ h.2
  simp only [all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ev_output h.1.1,ev_output h.1.2] at he
  have hz : (3:Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
  linear_combination -he - Finite.polynomial xs * hz

end Turns.Reversal.Poles.Secondary.Trans
