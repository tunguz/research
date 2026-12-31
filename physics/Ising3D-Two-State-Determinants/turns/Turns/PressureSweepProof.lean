import Turns.PressureSweepInsert

/-!
# A parity invariant for the sweep

The table entry indexed by a bit string counts exactly those selected edge
sets whose odd vertices are the labels stored at the set bit positions.
Reassigning a slot is valid when the incoming label has never been used
as an endpoint. Keeping only entries with the slot unset enforces parity
both at the outgoing vertex and at the new vertex.
-/

namespace Turns.Pressure.Sweep

open Finset Packed
open scoped Classical

variable {α : Type} [DecidableEq α] {s t : α → ℕ} {n w b : ℕ}

private def Fits (s t : α → ℕ) (n w b : ℕ) (l : List α) (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ i < 2^n, lane w i x =
    (∑ E ∈ l.toFinset.powerset.filter (Match s t n f i), (2^b)^E.card) % 2^w

private theorem start (s t : α → ℕ) (n w b : ℕ) : Fits s t n w b [] id 1 := by
  intro i hi
  have hm : Match s t n id i ∅ ↔ i = 0 := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < n
      · have h' := h k
        simp [degree, Nat.mod_eq_of_lt hk] at h'
        simpa using h'
      · have hh : i < 2^k := hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hh]
    · rintro rfl v
      simp [degree]
  rw [sum_filter]
  by_cases he : i = 0
  · simp [he, Match, degree, lane]
  · have h : 1 < 2^((w+1)*i) :=
      Nat.one_lt_two_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) he)
    simp [hm, lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, he]

private theorem reload {l : List α} {f : ℕ → ℕ} {x v : ℕ} (hn : 0 < n)
    (hf : f (v % n) = v ∨ fresh s t v l = true)
    (hx : Fits s t n w b l f x) :
    Fits s t n w b l (load n v f) (refresh n w v f x) := by
  by_cases hv : f (v % n) = v
  · have h : load n v f = f := by
      funext k
      by_cases hk : k = v % n <;> simp [load, hk, hv]
    simpa only [h, refresh, ite_eq_left hv] using hx
  have hnew := hf.resolve_left hv
  simp [fresh] at hnew
  intro i hi
  rw [refresh, ite_eq_right hv, lane_mask _ _ _ _ _ (Nat.mod_lt _ hn) hi]
  by_cases hs : i.testBit (v % n) = true
  · have hzero : l.toFinset.powerset.filter (Match s t n (load n v f) i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro E he hm
      have hd : degree s t E v = 0 := by
        refine sum_eq_zero fun e h ↦ ?_
        obtain ⟨a, b⟩ := hnew e (List.mem_toFinset.mp (mem_powerset.mp he h))
        simp [a, b]
      have h := hm v
      simp [hd, load, hs] at h
    simp [hs, hzero]
  · have he : Match s t n (load n v f) i = Match s t n f i := by
      funext E
      apply propext
      refine forall_congr' fun u ↦ ?_
      by_cases h : u % n = v % n <;> simp [load, h, hs]
    rw [ite_eq_right hs, he, hx i hi]

private theorem add_edge {l : List α} {f : ℕ → ℕ} {x : ℕ} {e : α}
    (hn : 0 < n) (hb : b ≤ w) (he : e ∉ l)
    (hs : f (s e % n) = s e) (ht : f (t e % n) = t e)
    (hd : s e % n ≠ t e % n) (hx : Fits s t n w b l f x) :
    Fits s t n w b (e :: l) f (bond w n b (s e % n) (t e % n) x) := by
  intro i hi
  have hj := Nat.mod_lt (s e) hn
  have hk := Nat.mod_lt (t e) hn
  have he' : e ∉ l.toFinset := by simpa using he
  rw [lane_bond _ _ _ _ _ _ _ hb hj hk hi, hx i hi, hx _ (xor_lt (xor_lt hi hj) hk),
    Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]
  rw [List.toFinset_cons, sum_filter, sum_filter, sum_filter, sum_powerset_insert he',
    Finset.mul_sum]
  congr 2
  apply sum_congr rfl
  intro E hE
  have hu : e ∉ E := fun hem ↦ he' (mem_powerset.mp hE hem)
  rw [card_insert_of_notMem hu, match_insert s t n f e E i hs ht hd hu, pow_succ', mul_ite,
    mul_zero]

private theorem run_fits (s t : α → ℕ) (hn : 0 < n) (hb : b ≤ w)
    (l : List α) (hl : valid s t n l = true) :
    Fits s t n w b l (labels s t n l) (run s t n w b l) := by
  induction l with
  | nil => exact start s t n w b
  | cons e l ih =>
    simp [valid] at hl
    obtain ⟨⟨⟨⟨hp, he⟩, hd⟩, hs⟩, ht⟩ := hl
    have h₁ := reload hn hs (ih hp)
    have h₂ : load n (s e) (labels s t n l) (t e % n) = t e ∨ fresh s t (t e) l = true := by
      simpa [load, Ne.symm hd] using ht
    rw [run, labels]
    exact add_edge hn hb he (by simp [load, hd]) (by simp [load]) hd (reload hn h₂ h₁)

/-- Reading the zero parity entry recovers the exact even-subset sum modulo
the lane size. -/
theorem run_eq (s t : α → ℕ) (hn : 0 < n) (hb : b ≤ w)
    (l : List α) (hl : valid s t n l = true) [DecidablePred (EvenSet s t)] :
    lane w 0 (run s t n w b l) =
      (∑ E ∈ l.toFinset.powerset.filter (EvenSet s t), (2^b)^E.card) % 2^w := by
  rw [run_fits s t hn hb l hl 0 (Nat.two_pow_pos _)]
  have he : l.toFinset.powerset.filter (Match s t n (labels s t n l) 0) =
      l.toFinset.powerset.filter (EvenSet s t) := by
    refine filter_congr fun E _ ↦ ?_
    simp [Match, EvenSet]
  rw [he]

end Turns.Pressure.Sweep
