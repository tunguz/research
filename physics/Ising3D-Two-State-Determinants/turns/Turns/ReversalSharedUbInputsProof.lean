import Turns.ReversalSharedUbNorm
import Turns.ReversalSharedUbPrune
import Turns.ReversalSharedUbInputs

/-! The pressure equations imply a common tropical balance for all the reduced inputs. -/

namespace Turns.Reversal.Ub.Trop
open Shared.Ux (Mon eval)

set_option maxRecDepth 200000
set_option maxHeartbeats 5000000
set_option Elab.async false

/-- The auxiliary coordinate of `Mon` is evaluated at zero in `Ub.row`. -/
private def ofMon (m : Mon) : Term :=
  ⟨if m.y = 0 then m.c else 0, m.e, m.t, m.r, m.i, 0, 0⟩

private def targetTerm (k : ℕ) : Term :=
  ⟨-Residue.pressure (2*k+4), 0, 0, 0, 0, 1, k⟩

/-- Collect *after* adding the polynomials so the coefficients reflect cancellations. -/
private noncomputable def equation (ks : List ℕ) : List Term :=
  (collect (ks.flatMap raw)).map ofMon ++ ks.map targetTerm

private def table : List (List ℕ × List Lin) :=
  [([0], input4), ([1], input6), ([2], input8), ([3], input10),
   ([4], input12), ([5], input14), ([6], input16), ([7], input18), ([4,6], input99)]

variable {K : Type*} [NormedField K] {D t r j y : K}

private lemma ofMon_eval (m : Mon) (f : K) :
    (ofMon m).eval D t r j f y = m.eval ⟨D,t,r,0,j⟩ := by
  by_cases h : m.y = 0
  · simp [ofMon, h, Term.eval, Mon.eval, Mon.bare, mul_assoc]
  · simp [ofMon, h, Term.eval, Mon.eval, Mon.bare, zero_pow h]

private lemma equation_zero
    (h : ∀ k : ℕ, k ≤ 7 → row D t r j k = row D t r j 0 * y ^ k * (Pressure.z (2*k+4) : K))
    (ks : List ℕ) (hk : ∀ k ∈ ks, k ≤ 7) :
    ((equation ks).map (fun m => m.eval D t r j (row D t r j 0) y)).sum = 0 := by
  simp only [equation, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    ofMon_eval]
  rw [← eval, eval_collect]
  induction ks with
  | nil => simp [eval]
  | cons k ks ih =>
    have hrow := h k (hk _ List.mem_cons_self)
    rw [Pressure.z_table_le_twenty _ (by have := hk k List.mem_cons_self; omega)] at hrow
    have ih' := ih (fun a ha => hk a (List.mem_cons_of_mem _ ha))
    rw [List.flatMap_cons, eval_append, List.map_cons, List.sum_cons, add_add_add_comm, ih',
      add_zero]
    rw [← row, hrow]
    simp only [targetTerm, Term.eval, pow_zero, pow_one, mul_one, Int.cast_neg]
    ring

private noncomputable def verifyInput (e : List ℕ × List Lin) : Bool :=
  let l := equation e.1
  decide (e.1 ≠ []) &&
  (e.1.all (fun k => decide (k ≤ 7)) &&
  (l.all Term.valid &&
  (unique (l.map Term.lin) && pruneOK (l.map Term.lin) e.2)))

private theorem verified : table.all verifyInput = true := by
  simp only [table, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem verified_at (e : List ℕ × List Lin) (he : e ∈ table) :
    e.1 ≠ [] ∧ (∀ k ∈ e.1, k ≤ 7) ∧ (∀ m ∈ equation e.1, m.valid = true) ∧
    unique ((equation e.1).map Term.lin) = true ∧
    pruneOK ((equation e.1).map Term.lin) e.2 = true := by
  simpa only [verifyInput, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    using List.all_eq_true.mp verified e he

private theorem has_target {ks : List ℕ} (hk : ks ≠ []) :
    ∃ m ∈ equation ks, m.d = 0 ∧ m.t = 0 ∧ m.r = 0 ∧ m.j = 0 := by
  obtain ⟨k, h⟩ := List.exists_mem_of_ne_nil ks hk
  exact ⟨targetTerm k, List.mem_append_right _ (List.mem_map_of_mem h), rfl, rfl, rfl, rfl⟩

/-- The first eight moment equations and their indicated sum impose a simultaneous
balance at one point, including when some of the four coordinates vanish. -/
theorem input_balance [CharZero K] [IsUltrametricDist K]
    (h₃ : ‖(3:K)‖ < 1) (hd : ‖D‖ < 1) (ht : ‖t‖ < 1) (hr : ‖r‖ < 1)
    (hj : ‖j‖ < 1) (hy : y ≠ 0) (hf : row D t r j 0 ≠ 0)
    (h : ∀ k : ℕ, k ≤ 7 → row D t r j k = row D t r j 0 * y ^ k * (Pressure.z (2*k+4) : K)) :
    ∃ p : Pt, Pos p ∧ ∀ l ∈ inputs, Balanced p l := by
  let L := table.map (fun e => equation e.1)
  have valid : ∀ l ∈ L, ∀ m ∈ l, m.valid = true := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact (verified_at e he).2.2.1
  have distinct : ∀ l ∈ L, (l.map Term.lin).Nodup := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact unique_nodup (verified_at e he).2.2.2.1
  have target : ∀ l ∈ L, ∃ m ∈ l, m.d = 0 ∧ m.t = 0 ∧ m.r = 0 ∧ m.j = 0 := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact has_target (verified_at e he).1
  have vanish : ∀ l ∈ L, (l.map (fun m => m.eval D t r j (row D t r j 0) y)).sum = 0 := by
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    exact equation_zero h _ (verified_at e he).2.1
  obtain ⟨p, hp, hb⟩ := tropicalize h₃ hd ht hr hj hf hy L valid distinct target vanish
  refine ⟨p, hp, ?_⟩
  intro l hl
  change l ∈ table.map Prod.snd at hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
  exact pruned hp (verified_at e he).2.2.2.2 (hb _ (List.mem_map_of_mem he))

end Turns.Reversal.Ub.Trop
