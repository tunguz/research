import Magnetization.Pairs

/-!
# Prefix counts at the stopping position

The deterministic comparison used in Proposition 2.2. A fixed cut on the
scale of ordinary coefficient nodes corresponds to a prefix of a word.
-/

noncomputable section
namespace Magnetization.Pairs

/-- The stopping position in node coordinates, assigning the final node
`2/3` on failure to observe the `n`th occupied pair. -/
def position (n : ℕ) (w : Word (3*n)) : ℝ :=
  (stop n w).elim ((2:ℝ)/3) (fun k ↦ k / ((n:ℝ)+k))

theorem position_mem (n : ℕ) (w : Word (3*n)) (hn : 0 < n) :
    position n w ∈ Set.Icc (0:ℝ) (2/3) := by
  unfold position stop
  cases h : waiting (n-1) w with
  | none => norm_num [Set.mem_Icc]
  | some k =>
    have hk : k ≤ 2*n := by have := waiting_bound h; omega
    have hk' : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk
    change (k:ℝ) / (n+k:ℝ) ∈ Set.Icc (0:ℝ) (2/3)
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem empties_le {m : ℕ} (t : ℕ) (w : Word m) : empties t w ≤ t := by
  induction m generalizing t with
  | zero => simp [empties]
  | succ m ih =>
    cases t with
    | zero => simp [empties]
    | succ t =>
      have := ih t (Fin.tail w)
      rw [empties]
      split <;> omega

/-- The prefix contains at least `r+1` occupied pairs precisely when the
stopping rule succeeded by its end. -/
theorem waiting_prefix_iff {m t : ℕ} (r : ℕ) (w : Word m) (ht : t ≤ m) :
    r + 1 + empties t w ≤ t ↔
      (waiting r w).elim False (fun k ↦ r + 1 + k ≤ t) := by
  induction m generalizing t r with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [waiting, empties]
  | succ m ih =>
    cases t with
    | zero =>
      cases waiting r w <;> simp [empties]
    | succ t =>
      have h := ih r (Fin.tail w) (show t ≤ m by omega)
      by_cases he : w 0 = (false, false)
      · cases r with
        | zero =>
          cases e : waiting 0 (Fin.tail w) <;>
            simp [waiting, empties, he, e] at h ⊢ <;> omega
        | succ r =>
          cases e : waiting (r+1) (Fin.tail w) <;>
            simp [waiting, empties, he, e] at h ⊢ <;> omega
      · cases r with
        | zero =>
          have := empties_le t (Fin.tail w)
          simp [waiting, empties, he]
          omega
        | succ r =>
          have h' := ih r (Fin.tail w) (show t ≤ m by omega)
          cases e : waiting r (Fin.tail w) <;>
            simp [waiting, empties, he, e] at h' ⊢ <;> omega

/-- A single length `m = ⌊n/(1-a)⌋` controls both tails for every marking. -/
theorem prefix_cut (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ∈ Set.Ico (0:ℝ) (2/3)) :
    ∃ m : ℕ, n ≤ m ∧ m ≤ 3*n ∧ ∀ w : Word (3*n),
      (position n w ≤ a → (empties m w : ℝ) ≤ (m:ℝ) * a) ∧
      (a < position n w → (m:ℝ)*a ≤ (empties m w : ℝ)) := by
  have hd : 0 < 1 - a := by linarith [ha.2]
  have hf : 0 ≤ (n:ℝ) / (1-a) := by positivity
  let m := ⌊(n:ℝ) / (1-a)⌋₊
  have hle : (m:ℝ) * (1-a) ≤ n := (le_div_iff₀ hd).mp (Nat.floor_le hf)
  have hlt : (n:ℝ) < ((m:ℝ) + 1) * (1-a) :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hnm : n ≤ m := (Nat.le_floor_iff hf).mpr ((le_div_iff₀ hd).mpr (by
    linarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) ha.1]))
  have hm : m ≤ 3*n := by
    have : (m:ℝ) ≤ 3*n := by
      linarith [mul_le_mul_of_nonneg_left ha.2.le (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    exact_mod_cast this
  refine ⟨m, hnm, hm, fun w ↦ ?_⟩
  have hcut : position n w ≤ a ↔ n + empties m w ≤ m := by
    have hw := waiting_prefix_iff (n-1) w hm
    rw [Nat.sub_add_cancel hn] at hw
    rw [hw, position, stop]
    cases waiting (n-1) w with
    | none => simp [not_le.mpr ha.2]
    | some k =>
      change ((k:ℝ) / (n+k:ℝ) ≤ a) ↔ n+k ≤ ⌊(n:ℝ) / (1-a)⌋₊
      rw [div_le_iff₀ (by positivity), Nat.le_floor_iff hf, le_div_iff₀ hd, Nat.cast_add]
      constructor <;> intro <;> linarith
  constructor
  · intro h
    have : (n:ℝ) + empties m w ≤ m := by exact_mod_cast hcut.mp h
    linarith
  · intro h
    have hfail : m+1 ≤ n+empties m w := Nat.succ_le_of_lt (lt_of_not_ge (mt hcut.mpr h.not_ge))
    have : (m:ℝ) + 1 ≤ n + (empties m w : ℝ) := by exact_mod_cast hfail
    linarith [ha.1]

end Magnetization.Pairs
