import Turns.CycleRowIndex

/-!
# Reflecting cyclic suffixes about the two transverse coordinate planes

An independent reflection in either transverse direction fixes the root
ray and preserves straight, reversed and cyclic turns. This lets the
packed recurrence use a single representative even on a reflection plane.
-/

namespace Turns.CycleRow.Fast
open Walk
open Residue (Var)

private def flipRay (f : Fin 3 → Bool) (r : Ray) : Ray :=
  (r.1, if f r.1 then !r.2 else r.2)

private theorem flip_twice (f : Fin 3 → Bool) : Function.Involutive (flipRay f) := by
  intro r
  cases h : f r.1 <;> simp [flipRay, h]

private def perm (f : Fin 3 → Bool) : Equiv.Perm Ray :=
  ⟨flipRay f, flipRay f, flip_twice f, flip_twice f⟩

private def reflect (f : Fin 3 → Bool) (p : Site) : Site :=
  fun j => if f j then -p j else p j

private theorem reflect_distance (f : Fin 3 → Bool) (p : Site) :
    distance (reflect f p) = distance p := by
  have h (i : Fin 3) : (reflect f p i).natAbs = (p i).natAbs := by
    unfold reflect
    split <;> simp
  simp only [distance, h]

private theorem reflect_step (f : Fin 3 → Bool) (p : Site) (r : Ray) :
    -step (perm f r) + reflect f p = reflect f (-step r + p) := by
  change -step (flipRay f r) + reflect f p = _
  funext i
  by_cases hi : i = r.1
  · subst i
    cases hf : f r.1 <;> cases hb : r.2 <;> simp [step, flipRay, reflect, hf, hb, add_comm]
  · simp [step, flipRay, reflect, hi]

variable {R : Type*} [CommRing R] (z : Var → R)

private theorem prepend_perm (f : Fin 3 → Bool) (r s : Ray) (u : Channels R) :
    prepend z (perm f r) (perm f s) u = prepend z r s u := by
  have h : rev (perm f r) = perm f (rev r) := by
    change rev (flipRay f r) = flipRay f (rev r)
    cases hf : f r.1 <;> simp [rev, flipRay, hf]
  simp only [prepend, h, (perm f).injective.eq_iff]
  rfl

private theorem suffix_perm (f : Fin 3 → Bool) (hf : f 0 = false)
    (n : ℕ) (r : Ray) (p : Site) :
    suffix z n (perm f r) (reflect f p) = suffix z n r p := by
  induction n generalizing r p with
  | zero =>
    have h : perm f root = root := by
      change flipRay f root = root
      simp [flipRay, root, hf]
    have hr : perm f r = root ↔ r = root := by
      conv => lhs; rhs; rw [← h]
      exact (perm f).injective.eq_iff
    simp only [suffix, hr, ← distance_zero, reflect_distance]
  | succ n ih =>
    rw [suffix, suffix, reflect_step]
    refine Fintype.sum_equiv (perm f).symm _ _ ?_
    intro s
    obtain ⟨t, rfl⟩ := (perm f).surjective s
    rw [Equiv.symm_apply_apply, ih, prepend_perm]

private def mirror (b : Bool) (v : ℕ) : Bool :=
  if v < 24 then true else if v = 24 then !b else false

/-- Make both transverse displacements nonnegative. For a zero
transverse displacement, choose the positive ray along that axis. -/
def canon (r : Ray) (d : ℕ) : Ray × ℕ :=
  let y := d / 64 % 64
  let z := d / 4096
  let b := ![false, mirror r.2 y, mirror r.2 z] r.1
  ((r.1, if b then !r.2 else r.2), d + 128 * (24 - y) + 8192 * (24 - z))

private theorem mirror_nat (b : Bool) (x : ℤ) (hx : x.natAbs ≤ 24) :
    ((if mirror b (x + 24).toNat then -x else x) + 24).toNat =
      (x + 24).toNat + 2 * (24 - (x + 24).toNat) := by
  unfold mirror
  split_ifs <;> first | contradiction | omega

theorem canon_ok (n : ℕ) (r : Ray) (p : Site) (hp : distance p ≤ 24) :
    ∃ (r' : Ray) (p' : Site), canon r (pack p) = (r', pack p') ∧
      distance p' = distance p ∧ suffix z n r' p' = suffix z n r p := by
  let f : Fin 3 → Bool :=
    ![false, mirror r.2 (p 1 + 24).toNat, mirror r.2 (p 2 + 24).toNat]
  refine ⟨perm f r, reflect f p, ?_, reflect_distance f p, suffix_perm z f rfl n r p⟩
  obtain ⟨_, hy, hz⟩ := unpack p hp
  simp only [canon, hy, hz]
  refine Prod.ext rfl ?_
  change pack p + _ + _ = pack (reflect f p)
  unfold distance at hp
  have h₀ : reflect f p 0 = p 0 := rfl
  have h₁ : (reflect f p 1 + 24).toNat =
      (p 1 + 24).toNat + 2 * (24 - (p 1 + 24).toNat) :=
    mirror_nat r.2 (p 1) (by omega)
  have h₂ : (reflect f p 2 + 24).toNat =
      (p 2 + 24).toNat + 2 * (24 - (p 2 + 24).toNat) :=
    mirror_nat r.2 (p 2) (by omega)
  rw [pack, pack, h₀, h₁, h₂]
  omega

end Turns.CycleRow.Fast
