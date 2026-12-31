import Turns.PressurePackedOps
import Turns.PressurePackedModel
import Ising.Shared.Strips.Slices.StripEval

/-!
# Correctness of the packed layer transfer

The invariant relates each packed entry separately to the corresponding
leaf of the library's exact transfer tree. It is preserved under each bond
operation and under adjoining a layer, even when the arithmetic wraps.
-/

namespace Turns.Pressure.Packed

open Ising3D Finset

private def Fits (w n x : ℕ) (T : BitTree) : Prop :=
  ∃ f : ℕ → ℕ, T = treeTab n f ∧ ∀ i < 2^n, lane w i x = f i % 2^w

private theorem initial (w n : ℕ) : Fits w n 1 (treeDelta n) := by
  refine ⟨_, treeDelta_eq_treeTab n, fun i _ ↦ ?_⟩
  by_cases hi : i = 0
  · simp [hi, lane]
  · have h : 1 < 2^((w+1)*i) :=
      Nat.one_lt_two_pow (Nat.mul_ne_zero (Nat.succ_ne_zero _) hi)
    simp [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, hi]

private theorem lane_vertical {w n b x i : ℕ} (hb : b ≤ w) (hi : i < 2^n)
    (j : ℕ) (hj : j ≤ n) :
    lane w i (vertical w n b x j) =
      ((2^b)^((range j).filter (fun k ↦ i.testBit k)).card * lane w i x) % 2^w := by
  induction j with
  | zero => simp [vertical, lane]
  | succ j ih =>
    rw [vertical, lane_weigh _ _ _ _ _ _ hb hj hi, ih (by omega), Nat.mul_mod_mod,
      range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp), pow_succ', Nat.mul_assoc]
    · rw [one_mul]

private theorem vertical_fits {w n b x : ℕ} {T : BitTree}
    (hb : b ≤ w) (h : Fits w n x T) :
    Fits w n (vertical w n b x n) (treeMulPop (2^b) T) := by
  obtain ⟨f, rfl, hf⟩ := h
  refine ⟨_, treeMulPop_treeTab _ _ _, fun i hi ↦ ?_⟩
  rw [lane_vertical hb hi _ le_rfl, hf i hi, Nat.mul_mod_mod]

private theorem bond_fits {w n b x j k : ℕ} {T : BitTree}
    (hb : b ≤ w) (hj : j < n) (hk : k < n) (h : Fits w n x T) :
    Fits w n (bond w n b j k x) (treeBond (2^b) j k T) := by
  obtain ⟨f, rfl, hf⟩ := h
  refine ⟨_, treeBond_treeTab hj hk _ _, fun i hi ↦ ?_⟩
  rw [lane_bond _ _ _ _ _ _ _ hb hj hk hi, hf i hi, hf _ (xor_lt (xor_lt hi hj) hk),
    Nat.mod_add_mod, ← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]

private theorem all_bonds {w n b x : ℕ} {T : BitTree} (hb : b ≤ w)
    (l : List (ℕ × ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 = 2^b ∧ e.2.1 < n ∧ e.2.2 < n)
    (h : Fits w n x T) :
    Fits w n (l.foldl (fun y e ↦ bond w n b e.2.1 e.2.2 y) x)
      (l.foldl (fun t e ↦ treeBond e.1 e.2.1 e.2.2 t) T) := by
  induction l generalizing x T with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨he, hj, hk⟩ := hl e List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, he]
    exact ih (fun a ha ↦ hl a (List.mem_cons_of_mem e ha)) (bond_fits hb hj hk h)

private theorem step_fits {w b W Z x : ℕ} {T : BitTree} (hb : b ≤ w) (h : Fits w (W*Z) x T) :
    Fits w (W*Z) (step w b W Z x) (layerStep W Z (2^b) (2^b) (2^b) T) := by
  refine all_bonds hb (layerBonds W Z (2^b) (2^b)) ?_ (vertical_fits hb h)
  intro e he
  have heq := layerBonds_eq_map W Z (fun _ ↦ 2^b)
  rw [heq] at he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have hm : a ∈ bonds (crossSection W Z) := by
    rw [← toFinset_stripBondList]
    exact List.mem_toFinset.mpr ha
  obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hm
  exact ⟨rfl, siteIdx_lt (Finset.mem_product.mp h₁).1, siteIdx_lt h₂⟩

/-- Exact equivalence of the two transfer calculations at the requested
precision. No limit on the number of layers or the size of the cross section. -/
theorem evaluate_eq (w b L W Z : ℕ) (hb : b ≤ w) :
    evaluate w b L W Z = stripModel W Z (2^b) (2^b) (2^b) L % 2^w := by
  have h : Fits w (W*Z) ((step w b W Z)^[L] 1)
      ((layerStep W Z (2^b) (2^b) (2^b))^[L] (treeDelta (W*Z))) := by
    induction L with
    | zero => exact initial w (W*Z)
    | succ L ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact step_fits hb ih
  obtain ⟨_, ht, h⟩ := h
  rw [evaluate, stripModel, ht, treeHead_treeTab]
  exact h 0 (Nat.two_pow_pos _)

end Turns.Pressure.Packed
