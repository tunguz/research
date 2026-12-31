import Turns.ReversalRepeatFinTransProof
import Turns.ReversalRepeatFinTransOutput

/-! # Projecting entire archive rows, including the pressure target -/
noncomputable section
namespace Turns.Reversal.Poles.Secondary.Trans
open MvPolynomial

theorem image_eval (w : ℕ) (q : ℤ) (xs : List ℕ) :
    all (image w (-(q : ZMod 3)).val xs) =
      weightedHomogeneousComponent weight w
        (eval₂Hom C (substitute q) (Finite.polynomial xs)) := by
  induction xs with
  | nil => simp [all,image,Finite.polynomial]
  | cons x xs ih =>
    have he : ev (Finite.decode (part w (-(q : ZMod 3)).val) x) =
        weightedHomogeneousComponent weight w
          (eval₂Hom C (substitute q) (Finite.decode Finite.mono x)) :=
      ev_part w q _ _ _ _ _ _ _ _ _
    change ev _ + all (image w (-(q : ZMod 3)).val xs) =
      weightedHomogeneousComponent weight w
        (eval₂Hom C (substitute q) (Finite.decode Finite.mono x + Finite.polynomial xs))
    rw [he,ih,map_add,map_add]

variable {R : ℕ → Poly} {q : ℤ} {n : ℕ} {xs : List ℕ}

theorem row_archive (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    (hn : n ∈ validRows q) (h18 : n ≠ 18) :
    row R n = Finite.polynomial (Conv.archive n) := by
  have he : n = 4 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 20 ∨
      n = 22 ∨ n = 24 ∨ n = 30 := by
    simp only [validRows, Set.mem_ofPred_eq] at hn
    split at hn <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn <;> omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Conv.fourth_eq_archive
  · exact ha.row8
  · exact ha.row10
  · exact ha.row12
  · exact ha.row14
  · exact ha.row16
  · exact ha.row20
  · exact h22
  · exact ha.row24
  · exact ha.row30

def pressure (q : ℤ) (n : ℕ) : Chain :=
  [term 0 0 0 0 0 (n/Residue.rootExponent n/2) (-Residue.target q n).val]

theorem pressure_eq (q : ℤ) (n : ℕ) :
    ev (pressure q n) = -C (Residue.target q n) * X 6 ^ (n / Residue.rootExponent n / 2) := by
  simp only [ev,pressure,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,val,term,base,pow_zero,one_mul]
  rw [← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly), ZMod.natCast_zmod_val, map_neg]

theorem compare_sound (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    (hn : n ∈ validRows q) (h18 : n ≠ 18) (h : compare q n xs = true) :
    Finite.polynomial xs = generator R q n := by
  rw [compare,Bool.and_eq_true] at h
  have hv := checked _ h.2
  change ev (pressure q n) + (ev (xs.map (Finite.decode output)) +
    all (image (n/Residue.rootExponent n/2) (-(q : ZMod 3)).val (Conv.archive n))) = 0 at hv
  rw [pressure_eq,ev_output h.1,image_eval,← row_archive ha h22 hn h18] at hv
  rw [generator,initial,rhs_valid q hn]
  linear_combination -hv

theorem agreement_sound (ha : Finite.ArchiveRows R) (h22 : R 22 = Finite.polynomial Finite.F22)
    {ns : List ℕ} {ls : List (List ℕ)}
    (hn : ∀ n ∈ ns, n ∈ validRows q ∧ n ≠ 18)
    (h : agreement q ns ls = true) :
    ls.map Finite.polynomial = ns.map (generator R q) := by
  induction ns generalizing ls with
  | nil => cases ls <;> simp_all [agreement]
  | cons n ns ih =>
    cases ls with
    | nil => simp [agreement] at h
    | cons x ls =>
      rw [agreement,Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := hn n (by simp)
      rw [List.map_cons,List.map_cons,compare_sound ha h22 h₁ h₂ h.1,
        ih (fun m hm => hn m (by simp [hm])) h.2]

end Turns.Reversal.Poles.Secondary.Trans
