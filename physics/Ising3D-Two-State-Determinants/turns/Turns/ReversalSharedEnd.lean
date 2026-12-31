import Turns.ReversalSharedEdge
import Turns.ReversalSharedUxTables

/-! # The remaining unit-b chart at a shared eigenvalue -/
noncomputable section
namespace Turns.Reversal.Shared
open Matrix Walk Poles IsUltrametricDist

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [IsAlgClosed K]
    {Q : ℚ} {s δ : K} {A B C : Mat K}

theorem to_chart_normalized
    (h₃ : ‖(3:K)‖ < 1) (tables : Tables K)
    (hQ : Q ≠ 0) (hs : s ≠ 0) (h : Poles.Rows Q s A B C)
    (hK : A - C = !![1,0;0,δ])
    (hx : ‖δ+C.trace‖ < 1) (hr : ‖C.trace/2‖ < 1)
    (hb : ‖B.trace‖ < 1) (hi : ‖(B*C).trace‖ < 1)
    (hL : ∃ l : K, (![1,l] ᵥ* (A+C) = ![1,l] ∧ ![1,l] ᵥ* B = 0) ∨
         (![1,l] ᵥ* (Aᵀ+Cᵀ) = ![1,l] ∧ ![1,l] ᵥ* Bᵀ = 0)) :
    ∃ θ D E r i y : K, 0 < ‖θ‖ ∧ ‖θ‖ < 1 ∧ ‖r‖ < 1 ∧ ‖i‖ < 1 ∧
      0 < ‖y‖ ∧ Fits (P θ D E r i) y Q ∧
      ((D = 1 ∧ ‖E‖ ≤ 1) ∨ (E = 1 ∧ ‖D‖ < 1)) := by
  obtain ⟨l,hl⟩ := hL
  refine to_chart h₃ (tables.boundary h₃) hQ hs ?_ hx hr hb hi
  intro n hn
  apply mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)
  rw [← shared_moments A B C δ l hK hl h.reversal, ← Poles.ruleOf, h n (by omega)]
  ring

open Ub in
private theorem chunk_y (n : ℕ) (q : ℕ) : (chunk n q).all (fun m => m.y == 0) = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [chunk, List.all_cons, ih]
    rfl

open Ub in
private theorem packed_y (p : List Ux.Mon) (words : List ℕ)
    (hp : p.all (fun m => m.y == 0) = true) :
    (p ++ chunks words).all (fun m => m.y == 0) = true := by
  rw [List.all_append, hp, Bool.true_and]
  unfold chunks
  induction words with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.all_append, chunk_y, ih]; rfl

open Ub in
private theorem raw_y : ∀ k, (raw k).all (fun m => m.y == 0) = true
  | 0 => packed_y p4head p4words (by decide +kernel)
  | 1 => packed_y p6head p6words (by decide +kernel)
  | 2 => packed_y p8head p8words (by decide +kernel)
  | 3 => packed_y p10head p10words (by decide +kernel)
  | 4 => packed_y p12head p12words (by decide +kernel)
  | 5 => packed_y p14head p14words (by decide +kernel)
  | 6 => packed_y p16head p16words (by decide +kernel)
  | 7 => packed_y p18head p18words (by decide +kernel)
  | 8 => packed_y p20head p20words (by decide +kernel)
  | 9 => packed_y p22head p22words (by decide +kernel)
  | 10 => packed_y p24head p24words (by decide +kernel)
  | 11 => packed_y p26head p26words (by decide +kernel)
  | 12 => packed_y p28head p28words (by decide +kernel)
  | 13 => packed_y p30head p30words (by decide +kernel)
  | 14 => packed_y p32head p32words (by decide +kernel)
  | 15 => packed_y p34head p34words (by decide +kernel)
  | 16 => packed_y p36head p36words (by decide +kernel)
  | _+17 => rfl

omit [CharZero K] [IsUltrametricDist K] [IsAlgClosed K] in
theorem Tables.ub (h : Tables K) (θ D r i : K) (ht : θ ≠ 0) (k : ℕ) (hk : k ≤ 7) :
    P θ D 1 r i k = Ub.row D θ r (i - 2*θ*r) k := by
  rw [h _ _ _ _ _ ht k hk, homEval, Ub.row, Ux.eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m hm
  have h0 : m.y = 0 := beq_iff_eq.mp (List.all_eq_true.mp (raw_y k) m hm)
  simp [term, Ux.Mon.eval, Ux.Mon.bare, h0]
  ring

end Turns.Reversal.Shared
