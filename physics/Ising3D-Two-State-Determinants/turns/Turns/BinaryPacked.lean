import Turns.BinaryStep

/-!
# Kernel verification of both binary derivative tables

Each starting state supplies eight columns. Independent checks let the kernel
release its cache of large naturals between starting states. The second seed
uses an unrolled version of the transition. `fast_eq` verifies that code
against the block specification for **every** input, by definitional equality.
-/

namespace Turns.Binary.Packed

private def fast148 (x : Nat → Nat) : Nat → Nat
  | 0 => 0 ^^^ (x 0 <<< 2850) ^^^ (x 5 <<< 5625) ^^^ (x 8 <<< 5698) ^^^
      (x 10 <<< 0) ^^^ (x 11 <<< 0)
  | 1 => 0 ^^^ (x 1 <<< 2850) ^^^ (x 4 <<< 5625) ^^^ (x 6 <<< 73) ^^^ (x 7 <<< 73) ^^^
      (x 8 <<< 5698)
  | 2 => 0 ^^^ (x 2 <<< 2848) ^^^ (x 4 <<< 5625) ^^^ (x 8 <<< 5698) ^^^ (x 9 <<< 5698) ^^^ (x 11 <<< 0)
  | 3 => 0 ^^^ (x 3 <<< 2848) ^^^ (x 5 <<< 5625) ^^^ (x 6 <<< 73) ^^^ (x 7 <<< 73) ^^^
      (x 8 <<< 5698)
  | 4 => 0 ^^^ (x 1 <<< 2850) ^^^ (x 4 <<< 5625) ^^^ (x 8 <<< 5698) ^^^ (x 9 <<< 5698) ^^^ (x 10 <<< 0)
  | 5 => 0 ^^^ (x 0 <<< 2850) ^^^ (x 2 <<< 2848) ^^^ (x 3 <<< 2848) ^^^ (x 5 <<< 5625) ^^^
      (x 8 <<< 5698)
  | 6 => 0 ^^^ (x 0 <<< 2850) ^^^ (x 2 <<< 2848) ^^^ (x 3 <<< 2848) ^^^ (x 6 <<< 73) ^^^
      (x 10 <<< 0) ^^^ (x 11 <<< 0)
  | 7 => 0 ^^^ (x 0 <<< 2850) ^^^ (x 2 <<< 2848) ^^^ (x 7 <<< 73) ^^^ (x 8 <<< 5698) ^^^ (x 10 <<< 0)
  | 8 => 0 ^^^ (x 1 <<< 2850) ^^^ (x 3 <<< 2848) ^^^ (x 6 <<< 73) ^^^ (x 7 <<< 73) ^^^
      (x 8 <<< 5698)
  | 9 => 0 ^^^ (x 1 <<< 2850) ^^^ (x 3 <<< 2848) ^^^ (x 4 <<< 5625) ^^^ (x 6 <<< 73) ^^^ (x 9 <<< 5698)
  | 10 => 0 ^^^ (x 1 <<< 2850) ^^^ (x 3 <<< 2848) ^^^ (x 5 <<< 5625) ^^^ (x 7 <<< 73) ^^^ (x 10 <<< 0)
  | 11 => 0 ^^^ (x 0 <<< 2850) ^^^ (x 1 <<< 2850) ^^^ (x 4 <<< 5625) ^^^ (x 11 <<< 0)
  | s => step 2776 2849 block148 x s

private def fastWalks (advance : (Nat → Nat) → Nat → Nat) (start : Nat) : Nat → Nat → Nat
  | 0 => fun s => if s = start then 1 else 0
  | k + 1 => advance (fastWalks advance start k)

private def fastDeriv (b c : Nat) (advance : (Nat → Nat) → Nat → Nat) (start k u a : Nat) : Bool :=
  (fastWalks advance start (k - 1) (2 * u + a)).testBit (c * k - shift b c u)

set_option Elab.async false

private theorem fast_eq : fast148 = step 2776 2849 block148 := by
  funext x s
  iterate 12
    cases s
    · rfl
    rename_i s
  rfl

private theorem fastDeriv_eq : fastDeriv 2776 2849 fast148 = derivative 2776 2849 block148 := by
  rw [fast_eq]
  have hw (s k : Nat) : fastWalks (step 2776 2849 block148) s k = walks 2776 2849 block148 s k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [fastWalks, walks, ih]
  funext s k u a
  unfold fastDeriv derivative
  rw [hw]

/-- The column for local index `a` at starting state `s`. Fixing the starting
ray `v`, enumerate the four perpendicular rays `u`, with two endpoint channels.
The first seed keeps only even columns, so its indices divide by two. -/
private def index (s a : Nat) : Nat :=
  let v := s / 2
  let u := dest (4 * v + a / 2)
  4 * (4 * u + (if v < u then v else v - 2)) + 2 * (a % 2) + s % 2

private def seed (v : Nat) : Prop :=
  ∀ (i : Fin 36) (a : Fin 8),
    let j := index (2 * v) a.val / 2
    (rows74.get i).testBit j =
      derivative 38 1444 block74 (2 * v) (2 * i.val + 4) (j / 8) (j % 2)

private instance (v : Nat) : Decidable (seed v) := by unfold seed; infer_instance

private theorem seedCheck0 : seed 0 := by decide +kernel
private theorem seedCheck1 : seed 1 := by decide +kernel
private theorem seedCheck2 : seed 2 := by decide +kernel
private theorem seedCheck3 : seed 3 := by decide +kernel
private theorem seedCheck4 : seed 4 := by decide +kernel
private theorem seedCheck5 : seed 5 := by decide +kernel

private theorem seed_all (s : Nat) (h : s < 6) : seed s := by
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact seedCheck0
  · exact seedCheck1
  · exact seedCheck2
  · exact seedCheck3
  · exact seedCheck4
  · exact seedCheck5

/-- The degree-74 table evaluated from the triangular blocks, entry by entry. -/
theorem rows_eq74 (i : Fin 36) (j : Fin 48) :
    (rows74.get i).testBit j.val =
      derivative 38 1444 block74 (2 * dest (j.val / 2))
        (2 * i.val + 4) (j.val / 8) (j.val % 2) := by
  have h : ∀ j : Fin 48, let v := dest (j.val / 2)
    v < 6 ∧ ∃ a : Fin 8, index (2 * v) a.val / 2 = j.val := by decide +kernel
  obtain ⟨hv, a, ha⟩ := h j
  have hh := seed_all _ hv i a
  dsimp only at hh
  rw [ha] at hh
  exact hh

private def part (s : Nat) : Prop :=
  ∀ (i : Fin 73) (a : Fin 8),
    let j := index s a.val
    (rows148.get i).testBit j =
      fastDeriv 2776 2849 fast148 s (2 * i.val + 4) (j / 16) ((j / 2) % 2)

private instance (s : Nat) : Decidable (part s) := by unfold part; infer_instance

private theorem check0 : part 0 := by decide +kernel
private theorem check1 : part 1 := by decide +kernel
private theorem check2 : part 2 := by decide +kernel
private theorem check3 : part 3 := by decide +kernel
private theorem check4 : part 4 := by decide +kernel
private theorem check5 : part 5 := by decide +kernel
private theorem check6 : part 6 := by decide +kernel
private theorem check7 : part 7 := by decide +kernel
private theorem check8 : part 8 := by decide +kernel
private theorem check9 : part 9 := by decide +kernel
private theorem check10 : part 10 := by decide +kernel
private theorem check11 : part 11 := by decide +kernel

private theorem part_all (s : Nat) (h : s < 12) : part s := by
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨
      s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11

/-- The degree-148 table evaluated from the 24 hexadecimal blocks. -/
theorem rows_eq148 (i : Fin 73) (j : Fin 96) :
    (rows148.get i).testBit j.val =
      derivative 2776 2849 block148 (2 * dest (j.val / 4) + j.val % 2)
        (2 * i.val + 4) (j.val / 16) ((j.val / 2) % 2) := by
  have h : ∀ j : Fin 96, let s := 2 * dest (j.val / 4) + j.val % 2
    s < 12 ∧ ∃ a : Fin 8, index s a.val = j.val := by decide +kernel
  obtain ⟨hs, a, ha⟩ := h j
  have hh := part_all _ hs i a
  dsimp only at hh
  rw [ha, fastDeriv_eq] at hh
  exact hh

end Turns.Binary.Packed
