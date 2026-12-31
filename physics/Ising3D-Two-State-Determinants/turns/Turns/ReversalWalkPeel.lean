import Mathlib.Data.Finset.Basic

/-!
# Isolate coefficients by three projections

Each pass constructs a table with two bits per bucket. The first bit
records an occurrence, and the second bit records a collision. Discard
indices without collisions. Any nonempty subset with no isolated point
would survive every pass. The checker only needs one-sided guarantees
for the two table bits, and works even if the input has duplicate indices.
-/
namespace Turns.Reversal.Packed

private def mask (h : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs =>
    let s := mask h xs
    let d := 1 <<< (2 * h x)
    s ||| d ||| ((s &&& d) <<< 1)

private theorem mask_occurs (h : ℕ → ℕ) (xs : List ℕ) {x : ℕ} (hx : x ∈ xs) :
    (mask h xs).testBit (2 * h x) = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [mask]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Or.inl (Or.inr (by simp [Nat.one_shiftLeft]))
    · exact Or.inl (Or.inl (ih hmem))

private theorem mask_collides (h : ℕ → ℕ) (xs : List ℕ) {x y : ℕ}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) (heq : h x = h y) :
    (mask h xs).testBit (2 * h x + 1) = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [mask]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hx with rfl | hx₁ <;>
      rcases List.mem_cons.mp hy with rfl | hy
    · contradiction
    · right
      simp [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.one_shiftLeft,
        heq, mask_occurs h xs hy]
    · right
      simp [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.one_shiftLeft,
        ← heq, mask_occurs h xs hx₁]
    · exact Or.inl (Or.inl (ih hx₁ hy))

private def pass (h : ℕ → ℕ) (xs : List ℕ) : List ℕ :=
  let s := mask h xs
  xs.filter (fun x => s.testBit (2 * h x + 1))

private theorem pass_preserves (h : ℕ → ℕ) {s : Finset ℕ} (xs : List ℕ)
    (hs : ∀ x ∈ s, x ∈ xs)
    (hc : ¬ ∃ x ∈ s, ∀ y ∈ s, h y = h x → y = x) :
    ∀ x ∈ s, x ∈ pass h xs := by
  intro x hx
  refine List.mem_filter.mpr ⟨hs x hx, ?_⟩
  apply Classical.byContradiction
  intro ht
  exact hc ⟨x, hx, fun y hy heq => Classical.byContradiction fun hne =>
    ht (mask_collides h xs (hs x hx) (hs y hy) (Ne.symm hne) heq.symm)⟩

/-- Each round makes one pass in each projection, in the order 0, 1, 2. -/
def peelCheck (hash : ℕ → ℕ → ℕ) : ℕ → List ℕ → Bool
  | 0, ds => ds.isEmpty
  | r+1, ds => peelCheck hash r (pass (hash 2) (pass (hash 1) (pass (hash 0) ds)))

theorem peelCheck_sound {hash : ℕ → ℕ → ℕ} {rounds : ℕ} {ds : List ℕ}
    (h : peelCheck hash rounds ds = true) :
    ∀ (s : Finset ℕ), s ⊆ ds.toFinset → s.Nonempty →
      ∃ j : ℕ, j < 3 ∧ ∃ x ∈ s, ∀ y ∈ s, hash j y = hash j x → y = x := by
  intro s hs hn
  have hm : ∀ x ∈ s, x ∈ ds := fun _ hx => List.mem_toFinset.mp (hs hx)
  clear hs
  apply Classical.byContradiction
  intro hc
  have hc' (j : ℕ) (hj : j < 3) :
      ¬ ∃ x ∈ s, ∀ y ∈ s, hash j y = hash j x → y = x :=
    fun p => hc ⟨j, hj, p⟩
  induction rounds generalizing ds with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    have hnil : ds = [] := List.isEmpty_iff.mp h
    simpa [hnil] using hm x hx
  | succ r ih =>
    rw [peelCheck] at h
    exact ih h (pass_preserves _ _ (pass_preserves _ _
      (pass_preserves _ _ hm (hc' 0 (by decide))) (hc' 1 (by decide))) (hc' 2 (by decide)))

end Turns.Reversal.Packed
