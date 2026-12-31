import Turns.ReversalRepeatFinTransRows
import Turns.ReversalRepeatFinTransTwist
import Turns.ReversalRepeatFinTransZero
import Turns.ReversalRepeatFinTransPositive
import Turns.ReversalRepeatFinTransNegative

/-! # Combining direct comparisons and comparisons with shared projections -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans

def count (q : ℤ) := if q = 0 then 7 else 6

theorem agreeHead (q : ℤ) (hq : q = 0 ∨ q = 1 ∨ q = -1) :
    agreement q ((orders q).take (count q)) ((rows q).take (count q)) = true := by
  rcases hq with rfl | rfl | rfl
  · exact agreeZero
  · exact agreePositive
  · exact agreeNegative

def large (merged : ℕ → List ℕ) (q : ℤ) (n : ℕ) (xs : List ℕ) : Bool :=
  xs.all (Finite.decode legal) && (merged n).all (Finite.decode legal) &&
    clear (collect [pressure q n, xs.map (Finite.decode output),
      (merged n).map (Finite.decode (signed (-(q : ZMod 3)).val))])

def tailChecks (merged : ℕ → List ℕ) (q : ℤ) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | n::ns, x::xs => large merged q n x && tailChecks merged q ns xs
  | _, _ => false

def Verified (merged : ℕ → List ℕ) : Prop :=
  ∀ n : ℕ, n=20 ∨ n=22 → all (image (n/2) 1 (Conv.archive n)) = Finite.polynomial (merged n)

variable {R : ℕ → Poly} {q : ℤ} {n : ℕ} {xs : List ℕ} {merged : ℕ → List ℕ}

theorem large_sound (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    (hm : Verified merged) (hn : n ∈ validRows q) (hh : n=20 ∨ n=22)
    (h : large merged q n xs = true) : Finite.polynomial xs = generator R q n := by
  have he : n / Residue.rootExponent n / 2 = n/2 := by
    rcases hh with rfl | rfl <;> decide
  simp only [large,Bool.and_eq_true] at h
  have hv := checked _ h.2
  simp only [all,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hv
  rw [pressure_eq,ev_output h.1.1,ev_signed _ h.1.2,← hm _ hh,← he,twist_image,image_eval,
    ← row_archive ha h22 hn (by omega)] at hv
  rw [generator,initial,rhs_valid q hn]
  linear_combination -hv

theorem tail_sound (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    (hm : Verified merged) {ns : List ℕ} {ls : List (List ℕ)}
    (hn : ∀ n ∈ ns, n ∈ validRows q ∧ (n=20 ∨ n=22))
    (h : tailChecks merged q ns ls = true) :
    ls.map Finite.polynomial = ns.map (generator R q) := by
  induction ns generalizing ls with
  | nil => cases ls <;> simp_all [tailChecks]
  | cons n ns ih =>
    cases ls with
    | nil => simp [tailChecks] at h
    | cons x ls =>
      rw [tailChecks,Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := hn n (by simp)
      rw [List.map_cons,List.map_cons,large_sound ha h22 hm h₁ h₂ h.1,
        ih (fun m hm => hn m (by simp [hm])) h.2]

theorem combine (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    (q : ℤ) (hq : q = 0 ∨ q = 1 ∨ q = -1)
    (hm : Verified merged)
    (ht : tailChecks merged q ((orders q).drop (count q)) ((rows q).drop (count q)) = true) :
    (rows q).map Finite.polynomial = (orders q).map (generator R q) := by
  have hh : ∀ n ∈ (orders q).take (count q), n ∈ validRows q ∧ n ≠ 18 := by
    simp only [validRows, Set.mem_ofPred_eq]
    rcases hq with rfl | rfl | rfl <;> decide
  have hT : ∀ n ∈ (orders q).drop (count q), n ∈ validRows q ∧ (n=20 ∨ n=22) := by
    simp only [validRows, Set.mem_ofPred_eq]
    rcases hq with rfl | rfl | rfl <;> decide
  have h := agreement_sound ha h22 hh (agreeHead _ hq)
  have h' := tail_sound ha h22 hm hT ht
  have he := congrArg₂ (· ++ ·) h h'
  simpa only [← List.map_append,List.take_append_drop] using he

end Turns.Reversal.Poles.Secondary.Trans
