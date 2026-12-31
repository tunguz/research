import Turns.CycleTraceWord

/-!
# Pointed one-axis contributions at the first two poles

The marked first position uses active axis zero. At minimal weight all
active positions then use that axis. A surviving inactive position is
isolated and on either of the two other axes. Counting these indexed
cyclic words gives the constant terms of the square and cube of the
two-axis phase, including the multiplicities of the two inactive axes.
-/

namespace Turns.Leading.Low

open Finset TraceWord

variable {n k : ℕ}

/-- Product of the constant terms of the inactive-axis factors at X = 1. -/
def c (w : Word n) : ℤ := ∏ j, ((-1 : ℤ) ^ b w j * (Nat.choose (2*b w j) (b w j) : ℤ))

def Valid (k : ℕ) (w : Word n) : Prop :=
  w 0 = .inl 0 ∧ (active w).card = k+1 ∧
  (∀ i, w i = .inl 0 ∨ ∃ h, w i = .inr h ∧ h ≠ 0) ∧
  ∀ i, i ∈ active w ∨ i+1 ∈ active w

instance (k : ℕ) (w : Word n) : Decidable (Valid k w) := by
  unfold Valid
  infer_instance

theorem Valid.compl {w : Word n} (h : Valid k w) : (active w)ᶜ.card = n - k := by
  rw [card_compl, Fintype.card_fin, h.2.1]
  omega

theorem Valid.short {w : Word n} (h : Valid k w) : n+1 ≤ 2 * (k+1) := by
  have he : #(active w)ᶜ ≤ #(active w) := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      exact (h.2.2.2 i).resolve_left (mem_compl.mp hi)
    · exact (Equiv.addRight (1 : Fin (n+1))).injective.injOn
  rw [h.compl, h.2.1] at he
  omega

/-- Restricting to the three letters allowed at minimal weight keeps the
finite coefficient calculations small. -/
private def point (a : Fin 3) : Fin 3 ⊕ Fin 3 := if a = 0 then .inl 0 else .inr a

private theorem inj : Function.Injective point := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private def value (k n : ℕ) : ℤ :=
  ∑ v : Fin (n+1) → Fin 3, let w := point ∘ v; if Valid k w then c w else 0

private theorem value_eq (k n : ℕ) :
    value k n = ∑ w : Rooted n, if Valid k w.val then c w.val else 0 := by
  trans ∑ w : Word n, if Valid k w then c w else 0
  · refine Fintype.sum_of_injective (fun v : Fin (n+1) → Fin 3 => point ∘ v)
      inj.comp_left _ _ ?_ (fun _ => rfl)
    intro w hw
    apply ite_eq_right
    intro hv
    apply hw
    refine ⟨fun i => axis (w i), ?_⟩
    funext i
    rcases hv.2.2.1 i with hi | ⟨h, hi, hh⟩
    · simp [hi, point, axis]
    · simp [hi, point, axis, hh]
  · symm
    refine Fintype.sum_of_injective (fun w : Rooted n => w.val)
      Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro w hw
    exact ite_eq_right fun h => hw ⟨⟨w, by rw [h.1]; rfl⟩, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem values :
    value 1 0 = 0 ∧ value 1 1 = 1 ∧ value 1 2 = -8 ∧ value 1 3 = 20 ∧
    value 1 4 = 0 ∧ value 1 5 = 0 ∧ value 2 0 = 0 ∧ value 2 1 = 0 ∧
    value 2 2 = 1 ∧ value 2 3 = -12 ∧ value 2 4 = 60 ∧ value 2 5 = -112 := by
  decide +kernel

variable {R : Type*} [CommRing R]

def term (k : ℕ) (α κ : R) (w : Word n) : R :=
  if Valid k w then
    (c w : R) * α ^ (k+1 - (active w)ᶜ.card) * κ ^ (active w)ᶜ.card
  else 0

private theorem sum_term (k n : ℕ) (α κ : R) :
    (∑ w : Rooted n, term k α κ w.val) =
      (value k n : R) * α ^ (k+1 - (n-k)) * κ ^ (n-k) := by
  rw [value_eq, Int.cast_sum, sum_mul, sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases h : Valid k w.val
  · simp [term, h, h.compl]
  · simp [term, h]

/-- A full sum over indexed words. The length is n + 1. -/
def form (k : ℕ) (α κ : R) : R :=
  ∑ n ∈ range 6, ∑ w : Rooted n, term k α κ w.val

theorem form_eq (hk : k = 1 ∨ k = 2) (α κ : R) :
    form k α κ = (axisPhase α κ ^ (k+1)).coeff (0,0) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,l,m⟩ := values
  rw [form]
  simp_rw [sum_term]
  rcases hk with rfl | rfl
  · rw [axisPhase_sq]
    norm_num [sum_range_succ, a,b,c,d,e,f]
    ring
  · rw [axisPhase_cube]
    norm_num [sum_range_succ, g,h,i,j,l,m]
    ring

theorem term_zero_of_long (hk : k = 1 ∨ k = 2) (hn : 6 ≤ n) (α κ : R) (w : Word n) :
    term k α κ w = 0 := by
  apply ite_eq_right
  intro h
  have := h.short
  omega

end Turns.Leading.Low
