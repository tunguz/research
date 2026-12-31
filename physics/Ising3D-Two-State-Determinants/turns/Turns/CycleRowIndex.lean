import Turns.CycleRowModel

/-!
# Packed displacements and pruning of cyclic walks

Use radix 64 with offset 24. No coordinate can overflow through the
largest total degree in the residue calculation. A suffix inside the
recurrence receives the remaining displacement, so a positive first
ray decreases the corresponding packed digit.
-/

namespace Turns.CycleRow
open Walk
open Residue (Var)

def distance (p : Site) : ℕ := (p 0).natAbs + (p 1).natAbs + (p 2).natAbs

def pack (p : Site) : ℕ :=
  (p 0 + 24).toNat + 64 * (p 1 + 24).toNat + 4096 * (p 2 + 24).toNat

def origin : ℕ := 24 + 64 * 24 + 4096 * 24

private def sep (n : ℕ) : ℕ := (n-24) + (24-n)

def pdist (d : ℕ) : ℕ := sep (d % 64) + sep (d / 64 % 64) + sep (d / 4096)

def shift (r : Ray) (d : ℕ) : ℕ :=
  ![if r.2 then d-1 else d+1, if r.2 then d-64 else d+64,
    if r.2 then d-4096 else d+4096] r.1

theorem distance_step (p : Site) (r : Ray) :
    distance (-step r + p) ≤ distance p + 1 ∧ distance p ≤ distance (-step r + p) + 1 := by
  rcases r with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [distance, step] <;> omega

theorem distance_zero {p : Site} : distance p = 0 ↔ p = 0 := by
  constructor
  · intro h
    unfold distance at h
    ext i
    fin_cases i <;> simp <;> omega
  · rintro rfl
    simp [distance]

theorem unpack (p : Site) (hp : distance p ≤ 24) :
    pack p % 64 = (p 0 + 24).toNat ∧ pack p / 64 % 64 = (p 1 + 24).toNat ∧
    pack p / 4096 = (p 2 + 24).toNat := by
  unfold distance at hp
  unfold pack
  omega

theorem pack_dist (p : Site) (hp : distance p ≤ 24) : pdist (pack p) = distance p := by
  obtain ⟨a,b,c⟩ := unpack p hp
  rw [pdist, a, b, c]
  unfold distance at *
  unfold sep
  omega

theorem pack_origin (p : Site) (hp : distance p ≤ 24) : pack p = origin ↔ p = 0 := by
  constructor
  · intro h
    apply distance_zero.mp
    rw [← pack_dist p hp, h]
    decide
  · rintro rfl
    rfl

theorem pack_shift (p : Site) (hp : distance p ≤ 23) (r : Ray) :
    pack (-step r + p) = shift r (pack p) := by
  rcases r with ⟨i,b⟩
  unfold distance at hp
  fin_cases i <;> cases b <;> simp [shift, pack, step] <;> omega

theorem prepend_zero {R : Type*} [CommRing R] (z : Var → R) (r s : Ray) :
    prepend z r s 0 = 0 := by
  funext j
  unfold prepend
  split_ifs <;> fin_cases j <;> simp [advance]

/-- The distance cutoff discards only identically zero contributions
before evaluating any of the six coordinates. -/
theorem suffix_outside {R : Type*} [CommRing R] (z : Var → R) (n : ℕ) (r : Ray)
    (p : Site) (hp : n < distance p) : suffix z n r p = 0 := by
  induction n generalizing p r with
  | zero =>
    have h : p ≠ 0 := mt distance_zero.mpr (Nat.ne_of_gt hp)
    simp [suffix, h]
  | succ n ih =>
    rw [suffix]
    apply Finset.sum_eq_zero
    intro s _
    have h := (distance_step p r).2
    rw [ih s _ (by omega), prepend_zero]

end Turns.CycleRow
